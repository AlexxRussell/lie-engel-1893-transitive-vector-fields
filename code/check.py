"""Exact small checks. Requires Python 3 and SymPy. Run python3 check.py."""
import signal
from sympy import Matrix, zeros, diag, eye, factorial, symbols, expand, Poly, simplify


def bracket(x, y):
    return x*y-y*x


def adjoint_nilpotent(x, y):
    # nilpotence index <= 2*7-1 for strictly triangular matrices of size <=7
    out = y
    for j in range(1, 14):
        y = bracket(x, y)
        out = out + y / factorial(j)
    assert y == zeros(x.rows)
    return out.applyfunc(expand)


def column(a):
    return a.reshape(a.rows**2, 1)


def rank_two(name, edges, up, cartan, factors):
    size = len(edges)+1
    assert size in (4,7)
    e = [zeros(size), zeros(size)]
    f = [zeros(size), zeros(size)]
    for j in range(size-1):
        i = edges[j]-1
        e[i][j, j+1] = up[j]
        f[i][j+1, j] = 1
    h = [bracket(e[i], f[i]) for i in range(2)]
    for i in range(2):
        for j in range(2):
            assert bracket(h[i], h[j]) == zeros(size)
            assert bracket(e[i], f[j]) == (h[i] if i == j else zeros(size))
            assert bracket(h[i], e[j]) == cartan[i][j]*e[j]
            assert bracket(h[i], f[j]) == -cartan[i][j]*f[j]
            if i != j:
                for generators in (e, f):
                    y = generators[j]
                    for k in range(1-cartan[i][j]):
                        y = bracket(generators[i], y)
                    assert y == zeros(size)
    E = e[0]+e[1]
    F = factors[0]*f[0]+factors[1]*f[1]
    H = bracket(E,F)
    assert bracket(H,E) == 2*E and bracket(H,F) == -2*F
    assert H == diag(*range(size-1, -size, -2))
    assert E**(size-1) != zeros(size)

    def roots(g):
        r = bracket(g[0],g[1])
        s = bracket(g[0],r)
        if size == 4:
            return g+[r,s]
        t = bracket(g[0],s)
        return g+[r,s,t,bracket(g[1],t)]

    pos, neg = roots(e), roots(f)
    basis = pos+h+neg
    dim = len(basis)
    assert dim == (10 if size == 4 else 14)
    mat = Matrix.hstack(*map(column, basis))
    rows = list(mat.T.rref()[1])
    assert len(rows) == dim
    inv = mat[rows, :].inv()
    def coords(x):
        v = inv*column(x)[rows,:]
        assert (mat*v-column(x)).applyfunc(expand) == zeros(size**2,1)
        return v

    # Verify closure of the matrix model, and that c is an abelian slice.
    for i in range(dim):
        for j in range(i):
            coords(bracket(basis[i], basis[j]))
    sl = neg[3:]
    assert all(bracket(x,y) == zeros(size) for x in sl for y in sl)
    z = symbols('z0:'+str(len(sl)))
    Z = sum((z[j]*sl[j] for j in range(len(sl))),zeros(size))
    axes = [E,F,H]
    def projected(g):
        return Matrix.hstack(*(coords(adjoint_nilpotent(Z,adjoint_nilpotent(g,x)))[-len(neg):,:] for x in axes))

    raw = projected(zeros(size))[:3,:]
    moved = projected(neg[2])
    test = moved[:3,:]
    extended = moved.row_join(eye(len(neg))[:,3:])
    assert raw.det() == 0
    assert test == Matrix([[1,factors[0],0],[cartan[0][1],factors[1],0],[(-2 if size == 4 else -4)*z[0],0,4]])
    assert extended.det() == test.det() != 0
    # Solve the full version of (5) for all basis inputs at once, symbolically in z.
    cols = pos+h+sl+[adjoint_nilpotent(Z,adjoint_nilpotent(neg[2],x)) for x in axes]
    M = Matrix.hstack(*(coords(x) for x in cols))
    assert M.det() == -test.det()
    inverse = M.inv()
    assert all(Poly(c, *z, domain='QQ') is not None for c in inverse)
    assert (M*inverse-eye(dim)).applyfunc(expand) == zeros(dim)
    print(name, 'dim',dim,'codim',dim-3,'unmoved det',raw.det(),
          'moved low rows',test.tolist(),'negative determinant',extended.det(),
          'full (5) determinant',M.det(),'polynomial inverse verified')
    return basis, coords, z, inverse


def scaling_control():
    # SL2/K with K trivial. u=exp(a e), t=diag(q,1/q), c=exp((z+z^2) f).
    # For Y=f after removing u: dz=q^2/(1+2z), h=0.
    z,y = symbols('z y')
    D = 1+2*z
    dz = simplify((y*D**2)**2/D)
    dy = simplify(-2*y*D.diff(z)*dz/D)
    assert expand(dz-y**2*D**3) == 0 and expand(dy+4*y**3*D**2) == 0
    # V = standard representation, F = y D^2. Check effect on a Heisenberg fibre.
    a,b,c,r,s,w = symbols('a b c r s w')
    Q = y*D**2
    g = Matrix([[1,a],[0,1]])*diag(Q,1/Q)*Matrix([[1,0],[z+z**2,1]])
    vec = (g.inv()*Matrix([b,c])).applyfunc(simplify)
    pr = [simplify(Q*vec[0]),simplify(Q*vec[1]),
          simplify(Q**2*(vec[0]*s/Q-vec[1]*r/Q)/2)]
    assert all(v.cancel().is_polynomial(a,b,c,r,s,w,y,z) for v in pr)
    assert not vec[0].is_polynomial(a,b,c,r,s,w,y,z)
    print('SL2 nonlinear slice:',dz,dy,'standard and central Heisenberg velocities clear')


if __name__ == '__main__':
    if hasattr(signal, 'alarm'):
        signal.alarm(60)
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    rank_two('C2 control', [1,2,1],[1,1,1],[[2,-2],[-1,2]],(3,4))
    rank_two('G2 instance', [1,2,1,1,2,1],[1,1,2,2,1,1],[[2,-3],[-1,2]],(6,10))
    scaling_control()
