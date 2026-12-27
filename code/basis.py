"""Make explicit rules in the unscaled root basis, with a kernel proof for each pair."""
from pathlib import Path
import signal, json
signal.alarm(10)
here=Path(__file__).resolve().parent
dest=here.parent/'lean/src/Principal'
t=json.loads((here/'terms.json').read_text())
names=t['basis']; size=t['denominator']
g=[n.upper() for n in names]
def gen(i):return '.'+g[i]
def assertion(i,j):
    if i==j:return '.zero','bracket_self _'
    if i<j:
        r,p=assertion(j,i)
        return f'.neg ({r})',f'reverse_law ({p})'
    entries=[(int(u)//size,k) for k,u in enumerate(t['structure'][i][j]) if u]
    if not all(u%size==0 for u in t['structure'][i][j]) or len(entries)>2:raise ValueError(entries)
    proof=f'pair_{names[i]}_{names[j]}'
    if not entries:return '.zero','zero_law '+proof
    a,r=entries[0]
    if len(entries)==1:return f'.one ({a}) {gen(r)}', f'one_law ({a}) {proof}'
    b,s=entries[1]
    return f'.two ({a}) {gen(r)} ({b}) {gen(s)}',f'two_law ({a}) ({b}) {proof}'
nums=range(len(g))
def install(f,body):
    p=dest/(f+'.lean')
    if p.exists() and p.read_text()!=body:raise ValueError('refusing to overwrite '+str(p))
    p.write_text(body)
s="""import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.BilinearMap

/-! Chevalley generators and successive unnormalized brackets in the two signs.
The short simple root comes first. -/
namespace Principal

inductive Gen
  | """+' | '.join(g)+"""
  deriving DecidableEq

instance : Fintype Gen where
  elems := {.E1,.E2,.E3,.E4,.E5,.E6,.H1,.H2,.F1,.F2,.F3,.F4,.F5,.F6}
  complete i := by cases i <;> decide

inductive Formula
  | zero
  | one (a : ℤ) (u : Gen)
  | two (a : ℤ) (u : Gen) (b : ℤ) (v : Gen)
  | neg (p : Formula)

def Formula.value {V : Type} [AddCommGroup V] (p : Formula) (m : Gen → V) : V :=
  match p with
  | .zero => 0
  | .one a u => a • m u
  | .two a u b v => a • m u + b • m v
  | .neg r => - r.value m

theorem Formula.map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (p : Formula) (m : Gen → V) (f : V →ₗ[ℂ] W) :
    f (p.value m) = p.value (fun i => f (m i)) := by
  induction p <;> simp [value,map_zsmul, *]

def rule : Gen → Gen → Formula
"""
for i in nums:
    for j in nums:s+=f'  | {gen(i)}, {gen(j)} => {assertion(i,j)[0]}\n'
install('Basis',s+'\nend Principal\n')
r="""import Principal.Linear
import Principal.Data
import Principal.Model

noncomputable section
namespace Principal
def raw : Gen → FieldData
"""
for i in nums:r+=f'  | {gen(i)} => {names[i]}\n'
r+="""
def field (g : Gen) : FieldPoly := scaled (raw g)
def realizationMap : Coeff →ₗ[ℂ] FieldPoly := extend field

end Principal
"""
install("RootData",r)
s="""import Principal.RootData
import Principal.Full

/-! All ordered pairs of unscaled vector fields. -/
noncomputable section
namespace Principal
"""
for i in nums:
    s+=f'\nprivate theorem row_{g[i]} : ∀ j, vfBracket (field {gen(i)}) (field j) = (rule {gen(i)} j).value field\n'
    for j in nums:
        s+=f'  | {gen(j)} => {assertion(i,j)[1]}\n'
s+='\ntheorem ordered_pairs : ∀ i j, vfBracket (field i) (field j) = (rule i j).value field\n'
for i in nums:s+=f'  | {gen(i)} => row_{g[i]}\n'
install('Ordered',s+'\n#print axioms ordered_pairs\nend Principal\n')
