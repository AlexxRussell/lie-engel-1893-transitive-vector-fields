"""Generate the eleven-component polynomial fields in (13) over QQ.
Requires Python 3 and SymPy. Run python3 fields.py for finite exact checks.
"""
import signal
from sympy import Matrix, QQ, factorial
from sympy.polys.rings import ring
from check import bracket, rank_two, adjoint_nilpotent


def fields():
    basis, coords, _, inverse = rank_two(
        'G2', [1,2,1,1,2,1], [1,1,2,2,1,1], [[2,-3],[-1,2]], (6,10))
    ring_q, *variables = ring('u1,u2,u3,u4,u5,u6,q1,q2,z0,z1,z2', QQ)
    q1,q2 = variables[6:8]
    mon = [q1,q2,q1*q2,q1**2*q2,q1**3*q2,q1**3*q2**2]
    zero = ring_q.zero
    # c[i][j] contains the rational coefficients of [basis[i],basis[j]].
    c = [[coords(bracket(X,Y)) for Y in basis] for X in basis]
    entries = [(i,j,k,QQ.convert(c[i][j][k]))
               for i in range(6) for j in range(14) for k in range(14)
               if c[i][j][k]]
    def ad_u(v):
        out = [zero]*14
        for i,j,k,b in entries:
            if v[j]:
                out[k] = out[k] + variables[i]*v[j]*b
        return out

    inv = [[ring_q.from_expr(inverse[i,j]) for j in range(14)] for i in range(14)]
    def one_field(X):
        # Y=exp(-ad U) exp(ad R) X. Heights lie between -5 and 5.
        v = [ring_q.from_expr(x) for x in coords(adjoint_nilpotent(basis[10], X))]
        Y = v[:]
        for k in range(1,11):
            v = ad_u(v)
            scalar = QQ((-1)**k, int(factorial(k)))
            Y = [a+scalar*b for a,b in zip(Y,v)]
        assert not any(ad_u(v))
        neg = [m*y for m,y in zip(mon,Y[8:])]
        correction = [sum((inv[i][j+8]*neg[j] for j in range(6)),zero)
                      for i in range(14)]
        B = [Y[i]+mon[i]*correction[i] for i in range(6)] + [zero]*8
        h1,h2 = (Y[i]+correction[i] for i in (6,7))
        dotq = [q1*(2*h1-h2), q2*(-3*h1+2*h2)]
        # Invert the left logarithmic derivative of exp U.
        du = B[:]
        v = B
        for scalar in (QQ(1,2),QQ(1,12),QQ(0),QQ(-1,720)):
            v = ad_u(v)
            du = [a+scalar*b for a,b in zip(du,v)]
        assert not any(ad_u(v))
        return [-a for a in du[:6]+dotq+correction[8:11]]
    return variables, [one_field(X) for X in basis], c


def check_samples():
    variables, fields_by_input, c = fields()
    print('Number of polynomial components',len(fields_by_input)*len(variables))
    # Evaluate each monomial and first derivative by prefix/suffix products.
    # No division, so this also handles zero parameter values.
    for point in ([0]*6+[1,1,0,0,0], [1,-2,1,0,2,-1,2,3,1,-1,2],
                  [-2,0,-1,2,-2,1,-1,2,-1,3,1]):
        powers = {}
        def jet(poly):
            out = [QQ.zero]*12
            assert len(poly) <= 1000
            for exp,coef in poly.items():
                if exp not in powers:
                    p = [point[j]**exp[j] for j in range(11)]
                    left,right = [1]*12,[1]*12
                    for j in range(11):
                        left[j+1] = left[j]*p[j]
                        right[10-j] = right[11-j]*p[10-j]
                    powers[exp] = [left[11]] + [
                        left[j]*right[j+1]*exp[j]*point[j]**(exp[j]-1) if exp[j] else 0
                        for j in range(11)]
                out = [a+coef*b for a,b in zip(out,powers[exp])]
            return out
        jets = [Matrix([jet(poly) for poly in row]) for row in fields_by_input]
        values = Matrix.hstack(*(m[:,0] for m in jets))
        assert values.rank() == 11
        if point[0] == 0:
            assert values[:,0]+values[:,1] == Matrix.zeros(11,1)
            assert 6*values[:,8]+10*values[:,9] == Matrix.zeros(11,1)
            assert 6*values[:,6]+10*values[:,7] == Matrix.zeros(11,1)
        count = 0
        for i in range(14):
            for j in range(i):
                assert jets[j][:,1:]*values[:,i]-jets[i][:,1:]*values[:,j] == values*c[i][j]
                count += 1
        print('point',point,'rank 11, exact bracket evaluations',count)
    # Use the root basis before the constant translation, to keep polynomials sparse.
    # This is an invertible constant automorphism and preserves structure constants.
    R = Matrix.hstack(*c[10])
    power = Matrix.eye(14)
    change = power
    for k in range(1,6):
        power = -R*power/k
        change = change+power
    assert R*power == Matrix.zeros(14)
    assert change.det() == 1
    def combine(coefficients, rows):
        return [sum((QQ.convert(coefficients[k])*rows[k][j] for k in range(14)
                     if coefficients[k]), variables[0].ring.zero) for j in range(11)]
    root_fields = [combine(change[:,i], fields_by_input) for i in range(14)]
    def differentiate(X,Y):
        return sum((a*Y.diff(x) for a,x in zip(X,variables) if a), variables[0].ring.zero)
    count = 0
    for i in range(14):
        for j in range(i):
            X,Y = root_fields[i],root_fields[j]
            expected = combine(c[i][j],root_fields)
            for k in range(11):
                assert differentiate(X,Y[k]) - differentiate(Y,X[k]) == expected[k]
            count += 1
    print('Exact polynomial bracket identities over QQ:',count)


if __name__ == '__main__':
    if hasattr(signal, 'alarm'):
        signal.alarm(60)
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    check_samples()
