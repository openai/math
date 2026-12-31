module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Polar
public import OAI.NumberTheory.Langlands.WireSys.Estimates
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws

/-! Spectator-test polarization in an attained system. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open scoped Ac

variable {N : Ac.{0}} [Tensor N]

/-- A coherent test on cuts with any spectator. -/
structure Flavor (T : WireSys N) (a : N) where
  loss {b} : T.pred (a ⊗ₒ b) → ℝ
  bound {b} (x : T.pred (a ⊗ₒ b)) : loss x ∈ Set.Icc 0 (T.mass (a ⊗ₒ b))
  mono {b} (x y : T.pred (a ⊗ₒ b)) : loss y ≤ loss x + gap x y
  subm {b} (x y : T.pred (a ⊗ₒ b)) :
    loss (x ⊔ y) + loss (x ⊓ y) ≤ loss x + loss y
  left {b} (x : T.pred (a ⊗ₒ b)) (d) : loss (T.ten.cyl12 d x) = loss x * T.mass d
  right {b} (x : T.pred (a ⊗ₒ b)) (d) : loss (T.ten.cyl13 d x) = loss x * T.mass d

variable {T : WireSys N} {a b : N}

instance : Inhabited (Flavor T a) where
  default := ⟨fun _ => 0, fun _ => ⟨le_rfl,T.mass_nonneg _⟩,
    fun _ _ => le_add_of_nonneg_right (gap_nonneg ..), fun _ _ => le_rfl,
    fun _ _ => (zero_mul _).symm, fun _ _ => (zero_mul _).symm⟩

def Flavor.plain (f : Flavor T a) (x : T.pred a) :=
  f.loss (T.ten.cyl (tUnit N) x)

lemma Flavor.cyl (f : Flavor T a) (x : T.pred a) (b) :
    f.loss (T.ten.cyl b x) = f.plain x * T.mass b := by
  rw [Flavor.plain, ← f.left,T.ten.cyl12_cyl,
    ← T.ten.cyl13_cyl,f.right,T.mass_unit,mul_one]

/-- Bare answer retaining every spectator test, at small uniform cost. -/
structure Sweet (T : WireSys N) {a b : N} (p : T.pred (a ⊗ₒ b)) (x : T.pred a)
    (c ε : ℝ) : Prop where
  small : (1-c) * rk x ≤ rk p + ε
  test (f : Flavor T a) : c/2 * f.plain x ≤ f.loss p + ε

namespace Sweet

structure Cell (T : WireSys N) (a : N) where
  b : N
  thin : T.mass b = 1
  cut : T.pred (a ⊗ₒ b)

variable (x y : Cell T a)

abbrev l := T.ten.cyl12 y.b x.cut
abbrev r := T.ten.cyl13 x.b y.cut

def grow (q : T.pred (a ⊗ₒ x.b ⊗ₒ y.b)) : Cell T a :=
  ⟨_, by rw [T.mass_tensor,x.thin,y.thin,mul_one], q⟩

lemma rk_l : rk (l x y) = rk x.cut := by rw [l,T.rk_cyl12,y.thin,mul_one]
lemma rk_r : rk (r x y) = rk y.cut := by rw [r,T.rk_cyl13,x.thin,mul_one]

lemma swap : gap (r x y) (l x y) = gap (l y x) (r y x) := by
  rw [← T.gap_map_hom ((tLeft a).iso (tBraid x.b y.b))]
  change gap (T.map (a ◁ₐ _) _) (r y x) = _
  rw [r,TensorPP.cyl13, ← T.map_seq, ← wl_seq,tSymmetry,tMap_aid,T.map_aid]

def polar (T : WireSys N) (a : N) : Polar (Cell T a) where
  size x := rk x.cut
  fresh x y := gap (l x y) (r x y)
  join x y := grow x y (l x y ⊔ r x y)
  meet x y := grow x y (l x y ⊓ r x y)
  mild := ⟨T.mass a,fun x => ⟨T.rk_nonneg _, (T.rk_le_mass _).trans_eq
    (by rw [T.mass_tensor,x.thin,mul_one])⟩⟩
  nonneg _ _ := gap_nonneg ..
  left x y := by rw [gap_eq,rk_r,add_sub_cancel]; rfl
  right x y := by rw [← swap,gap_eq,rk_l,sup_comm (r x y),add_sub_cancel]; rfl
  add x y := by
    change rk (l x y ⊔ r x y) + rk (l x y ⊓ r x y) = _
    rw [rk_sup_add_rk_inf,rk_l,rk_r]

lemma tester (f : Flavor T a) : (polar T a).Tester (fun x => f.loss x.cut) where
  nonneg x := (f.bound _).1
  mono x y := by
    have h := f.mono (l x y) (r x y)
    rw [l,r,f.left,f.right,x.thin,y.thin,mul_one,mul_one] at h
    exact h
  subm x y := (f.subm (l x y) (r x y)).trans_eq (by
    rw [l,r,f.left,f.right,x.thin,y.thin,mul_one,mul_one])

theorem pick [T.Attained] (thin : T.mass b = 1) (p : T.pred (a ⊗ₒ b))
    {c ε : ℝ} (pc : 0 < c) (sc : c < 1) (pe : 0 < ε) :
    ∃ x, Sweet T p x c ε := by
  obtain ⟨y,size,fresh,test⟩ := (polar T a).select ⟨b,thin,p⟩ pc sc
    (show 0 < ε/4 by linarith)
  change (1-c)*rk y.cut ≤ rk p at size
  change gap (l y y) (r y y) ≤ ε/4 at fresh
  obtain ⟨x,d⟩ := T.descend (by rw [y.thin]; exact one_pos) y.cut
  rw [y.thin,mul_one,WireSys.replicaDist,dist_eq_rdist,dist_eq_rdist] at d
  have h : rdist (T.ten.cyl y.b x) y.cut ≤ ε/2 := d.trans (by
    change gap (l y y) (r y y) + gap (r y y) (l y y) ≤ _
    rw [swap]; linarith only [fresh])
  refine ⟨x,⟨?_,fun f => ?_⟩⟩
  · have h' := ((le_abs_self _).trans (abs_rk_sub_le_rdist ..)).trans h
    rw [T.rk_cyl,y.thin,mul_one] at h'
    linarith only [size,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr sc.le),
      pe,mul_pos pc pe]
  · have h' := (f.mono y.cut (T.ten.cyl y.b x)).trans (add_le_add le_rfl
      ((gap_le_rdist ..).trans ((rdist_comm ..).trans_le h)))
    rw [f.cyl,y.thin,mul_one] at h'
    have k : c/2 * f.loss y.cut ≤ f.loss p + ε/4 := test _ (tester f)
    linarith only [mul_le_mul_of_nonneg_left h' pc.le,k,
      mul_le_mul_of_nonneg_right sc.le pe.le,pe]

end Sweet
end OAI.NumberTheory.Langlands.LatticeModifications.Point
