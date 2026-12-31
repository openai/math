module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WellDrops
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WellFlash
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Nozzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelPlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Stretch

/-!
# A stroke and its sprinkler

Scale to simultaneously integral velocities and stroke.
The comb for a well is the plain plumbing, with wet min-formula
at wing zero; dry labels avoid the section altogether.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Space _root_.CategoryTheory Lintel
variable {R : Roster} {S : Shape R} {A : Ordnance S} {b : Basin A.D S}
variable {g : Badge S R.home} {X : A.Rig}

/-- Integral certificate. -/
structure Blob (b : Basin A.D S) (X : A.Rig) (d : VDivR X.farm.param) where
  L : VLine X.farm.param
  σ : L.Sec
  extends' : L.Extends σ
  m : ℕ
  N : Option S.Rung → ℕ
  splash : A.Splashes b m N
  eq : m • d = RealCoeff.of L.div
  day : X.farm.Day S.dim


variable {d : VDivR X.farm.param}
namespace Blob
variable (r : Blob b X d)

def dot : Cup.Stroke X.farm.gd := ⟨_,r.σ,r.extends'.inv r.day.good⟩

lemma zeros : r.dot.zeros = VDivR.supp d := by
  rw [VDivR.supp_eq r.day.good.toRegular r.extends'.effective r.splash.pos r.eq,
    r.extends'.supp r.day.good.toRegular]; rfl

lemma exists_blob (day : X.farm.Day S.dim) (t : A.Tuned) (v : b.Valid) (eff : VDivR.Eff d) :
    Nonempty (Blob b X d) := by
  obtain ⟨k,p,e⟩ := splashes t v
  obtain ⟨n,pn,a,h,r⟩ := eff
  obtain ⟨N,s⟩ := e (k*n) (Nat.mul_pos p pn) (dvd_mul_right _ _)
  obtain ⟨L,eq,σ,se⟩ := h.nsmul k
  exact ⟨⟨L,σ,se,k*n,N,s,by rw [mul_smul,r,← map_nsmul,eq],day⟩⟩

lemma eff (r : Blob b X d) : VDivR.Eff d :=
  ⟨_,r.splash.pos,_,r.extends'.effective,r.eq⟩

lemma planted (s : Sprinkler b g X d) : Planted X.farm r.dot (fun _ : Unit => g) where
  vertical := by rw [Vertical,r.zeros]; exact r.day.sees r.eff
  orchard := s.orchard
  contains := by rw [r.zeros,Set.iUnion_const]; exact s.supported

lemma coeff (V : ValEnv R.k) {x : X.farm.space V.R}
    (ht : X.farm.param.val x ≠ 0) (l : r.dot.L.val.Frame x) :
    V.val (V.ι (l.coeff (r.dot.s.eval x))) =
      r.m * VDivR.eval V x ht d := by
  rw [← nsmul_eq_mul,← map_nsmul,r.eq,VDivR.eval_of]
  exact (r.extends'.height V ht l).symm

lemma span :
    (r.m:ℝ) • X.farm.cl d = GD.linePull X.farm.gdSp r.dot.cl := by
  rw [Nat.cast_smul_eq_nsmul,← map_nsmul,r.eq]
  change EPicR.pull X.farm.gdSp (VDivR.cls (RealCoeff.of r.L.div)) = _
  rw [VDivR.cls_of]; rfl

lemma stretch {m} (hf : LiesOver X.farm X.M.map m)
    (hi : (1:ℕ∞) ≤ X.O.level) (y w t) :
    Stretch X.farm X.M.map r.dot y
      (X.farm.hrz w - X.farm.cl (t • d)) (t/r.m) := by
  apply Stretch.horizontal hf (EPicR.pull (S.forgetMap hi) (S.widthPrice w))
  rw [← r.span, map_smul, smul_smul,div_mul_cancel₀ _ r.splash.real_pos.ne',
    sub_add_cancel, X.farm.hrz_eq hi, Special.pull_low]
  rfl

private lemma many {α β : Type*} {P : α → β → Prop} {a a' b b'}
    (h : P a b) (g : P a' b') (m n : ℕ) :
    List.Forall₂ P (List.replicate m a ++ List.replicate n a')
      (List.replicate m b ++ List.replicate n b') := by
  induction m with
  | zero =>
    induction n with
    | zero => exact .nil
    | succ n ih => exact .cons g ih
  | succ m ih => exact .cons h ih

lemma stretches {m} (hf : LiesOver X.farm X.M.map m)
    (hi : (1:ℕ∞) ≤ X.O.level) (y w t k) :
    List.Forall₂ (Stretch X.farm X.M.map r.dot y)
      (rays w (t • d) k) (chords S (t/r.m) k) := by
  apply many
  · have z : Stretch _ _ _ _ _ _ := r.stretch hf hi y w (0:ℝ)
    rw [zero_smul,map_zero,sub_zero,zero_div] at z
    exact @z
  · intro V v; exact r.stretch hf hi y w t v

variable (s : Sprinkler b g X d) (i : A.D.Stone)

include s in
lemma dry (hi : i ∉ A.D.plaques.extend b.U) :
    Dry X.farm X.M.map r.dot (X.O.spIncl.app (X.r.lands g i)) := by
  rintro ⟨x,p,e⟩
  rw [r.zeros] at p
  obtain ⟨y,hy⟩ := r.day.sees r.eff p
  obtain ⟨a,z⟩ := r.day.center y
  have hx : a.center = x := z.trans hy
  have pos := (a.center_mem r.day.good.toRegular r.eff).mp (hx.symm ▸ p)
  have hc : a.A.center (X.M.map.app a.x) = Axle.spot (X.O.spIncl.app (X.r.lands g i)) :=
    (congrArg (ptMap X.M.map) hx).trans e
  exact pos.ne' (s.dry i hi a.A a.x a.hx hc)

lemma low (X : A.Rig) (g : Badge S R.home)
    (V : ValEnv R.k) (u : X.O.space V.R)
    (hc : V.center u = Axle.spot (X.O.spIncl.app (X.r.lands g i))) :
    V.center (X.O.base.app u) = Axle.spot (g.low X.O.level) := by
  have eq : X.O.base.app (X.O.spIncl.app (X.r.lands g i)) = g.low X.O.level := by
    let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
    exact X.r.base g.inspector i
  change ptMap X.O.base (V.center u) = _
  rw [hc]
  unfold Axle.spot
  rw [← bpt_comp,Category.assoc,ofPoint_comp,eq]

include s in
lemma wet [NeZero X.O.level] (hi : i ∈ A.D.plaques.extend b.U) :
    Wet X.farm X.M.map r.dot (X.O.spIncl.app (X.r.lands g i))
      (Comb.plumb (g.low X.O.level)) r.N where
  pos := r.splash.positive
  formula V x hc v e hw ht l := by
    let y := X.O.base.app (X.M.map.app x)
    let z := (Shape.rung (g.low X.O.level)).app y
    have hz := g.center_rung V y (low i X g V _ hc)
    rw [Comb.plumb_W] at hw
    have eq : v = _ := show v = X.O.forget.app (X.M.map.app x) from e
    subst v
    have q := (g.plumb_of_wing y hw).symm
    have w := s.wet i hi V x ht hc z hz q
    let a := hose (Comb.plumb (g.low X.O.level)) (X.O.forget.app (X.M.map.app x))
    have az : a none = X.farm.param.val x := rfl
    have aj j : a (some j) = core.proj R.p V.R (z j) := by
      unfold a
      erw [hose,Comb.plumb_z]
      rfl
    rw [r.coeff V ht l]
    exact r.splash.spray V a _ ht (by simp only [az,aj]; exact w)

end Blob
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
