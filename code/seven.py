"""Emit an independently readable pair of simple matrix strings and their root vectors."""
from pathlib import Path
from check import rank_two
import signal
signal.alarm(80)
b,*_=rank_two('G2',[1,2,1,1,2,1],[1,1,2,2,1,1],[[2,-3],[-1,2]],(6,10))
names='E1 E2 E3 E4 E5 E6 H1 H2 F1 F2 F3 F4 F5 F6'.split()
out=Path(__file__).resolve().parents[1]/'lean/src/Principal/Seven.lean'
lines=['''import Principal.Model
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A matrix model on the seven-dimensional fundamental module over the integers.
The root vectors are verified against the entire bracket table over the integers
before applying the scalar map to the complex numbers. -/
namespace Principal
abbrev Seven := Fin 7
abbrev Integral := Matrix Seven Seven ℤ
abbrev Fundamental := Matrix Seven Seven ℂ

def matrixEntry (g : Gen) (i j : Seven) : ℤ :=
  match g,i.val,j.val with''']
for name,mat in zip(names,b):
    for (i,j),v in sorted(mat.todok().items()):
        lines.append('  | .%s,%d,%d => %d'%(name,i,j,v))
lines.append('''  | _,_,_ => 0

def basisZ (g : Gen) : Integral := Matrix.of (matrixEntry g)

def dot7 (A B : Integral) (i j : Seven) : ℤ :=
  A i 0 * B 0 j + (A i 1 * B 1 j + (A i 2 * B 2 j +
  (A i 3 * B 3 j + (A i 4 * B 4 j + (A i 5 * B 5 j + A i 6 * B 6 j)))))

theorem dot7_spec (A B : Integral) (i j : Seven) : dot7 A B i j = (A*B) i j := by
  simp [dot7,Matrix.mul_apply,Fin.sum_univ_succ]

def matchEntry (g h : Gen) (i j : Seven) : Bool :=
  decide (dot7 (basisZ g) (basisZ h) i j - dot7 (basisZ h) (basisZ g) i j =
    (rule g h).value (fun k => matrixEntry k i j))

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem verified_entries : ∀ (g h : Gen) (i j : Seven), matchEntry g h i j = true := by
  decide +kernel

lemma formula_apply (p : Formula) (i j : Seven) :
    p.value basisZ i j = p.value (fun k => matrixEntry k i j) := by
  induction p <;> simp [Formula.value,basisZ, *]

theorem integer_brackets (g h : Gen) :
    basisZ g * basisZ h - basisZ h * basisZ g = (rule g h).value basisZ := by
  ext i j
  rw [Matrix.sub_apply,formula_apply,← dot7_spec,← dot7_spec]
  exact of_decide_eq_true (verified_entries g h i j)

noncomputable section

def toC : Integral →+* Fundamental := (Int.castRingHom ℂ).mapMatrix
def basisC (g : Gen) : Fundamental := toC (basisZ g)
def standard : Coeff →ₗ[ℂ] Fundamental := extend basisC

lemma basisC_apply (g : Gen) (i j : Seven) :
    basisC g i j = (matrixEntry g i j : ℂ) := rfl

lemma formula_cast (p : Formula) : toC (p.value basisZ) = p.value basisC := by
  induction p <;> simp only [Formula.value,map_neg,map_add,map_zero,map_zsmul, *] <;> rfl

def commutator : Fundamental →ₗ[ℂ] Fundamental →ₗ[ℂ] Fundamental :=
  LinearMap.mul ℂ Fundamental - (LinearMap.mul ℂ Fundamental).flip

theorem basis_brackets (g h : Gen) : commutator (basisC g) (basisC h) =
    (rule g h).value basisC := by
  have eq := congrArg toC (integer_brackets g h)
  rw [map_sub,map_mul,map_mul,formula_cast] at eq
  exact eq

theorem standard_brackets (x y : Coeff) :
    standard x * standard y - standard y * standard x = standard (tableBracket x y) :=
  extend_respects commutator basisC basis_brackets x y

def readOff (m : Fundamental) : Coeff''')
for idx,(name,mat) in enumerate(zip(names,b)):
    if name=='H2':
        lines.append('  | .H2 => m 1 1 + m 0 0')
        continue
    (i,j),k=next(((ij,v) for ij,v in sorted(mat.todok().items()) if all(n==idx or not M[ij] for n,M in enumerate(b))))
    lines.append(f'  | .{name} => m {i} {j} / ({k})')
lines.append('''
set_option maxHeartbeats 2800000 in
theorem readOff_standard (x : Coeff) : readOff (standard x) = x := by
  funext g
  unfold standard
  rw [extend_sum,sum_gen]
  cases g <;> norm_num [readOff,Matrix.smul_apply,basisC_apply,matrixEntry] <;> ring

theorem standard_injective : Function.Injective standard :=
  (show Function.LeftInverse readOff standard from readOff_standard).injective

#print axioms standard_brackets
#print axioms standard_injective
end
end Principal''')
out.write_text('\n'.join(lines)+'\n')
