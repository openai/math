module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.API

/-!
# Pricing an actual union

We need not assume a liftability criterion for the union torch itself.
Compute a triangulated meet; slice this record by scalar triangles.
`Pin.quest` supplies the joint wages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT Oriel _root_.CategoryTheory

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  [Serre.Available.{0}]

namespace Foyer
variable {s : Foyer P I} {c : Seal.Mode} (w : s.seed) (z : (s.V c).C.Obj → ℂ)

/-- Claimed total wage on a positive reading. -/
def Salary (a : Plate s.lamps) (p : ℂ) :=
  ∃ X, ∃ f : X ⟶ _, Stern.Pos s.U s.G s.m c w a f ∧ z X = p

variable {w z} {a b : Plate s.lamps} {p q : ℂ}

namespace Salary
variable (k : Stern.Active s.U s.G s.m c w)
include k

lemma top : Salary w z ⊤ (z (s.ord c w)) := ⟨_,_,k.id,rfl⟩

lemma twin (h : Salary w z a p) (eq : Twin s.station a b) :
    Salary w z b p :=
  let ⟨_,_,x,y⟩ := h; ⟨_,_,k.twin x eq,y⟩

variable (hz : s.Takes z)
include hz

lemma value (h : Salary w z a p)
    {X} {f : X ⟶ _} (hf : Stern.Pos s.U s.G s.m c w a f) :
    z X = p := by
  obtain ⟨_,_,x,y⟩ := h
  obtain ⟨i,-⟩ := k.same hf x (.refl _)
  exact (hz.iso i).trans y

lemma inf (span : Below s.station ⊤ (a ⊔ b))
    (h : Salary w z a p) (j : Salary w z b q) :
    Salary w z (a ⊓ b) (p + q - z (s.ord c w)) := by
  obtain ⟨_,_,x,rfl⟩ := h
  obtain ⟨_,_,y,rfl⟩ := j
  obtain ⟨_,_,t,_,-,_,_,e,d⟩ := k.meet x y span
  refine ⟨_,_,t,?_⟩
  rw [hz e.ext, hz d.ext]
  abel

omit hz in
lemma start [WhAPI] (hc : c.up) {r} (h : s.Beacon r) {y} (hy : 0 ≤ y) :
    Salary w z (s.badge r y) (z (s.ord c w) + s.bonus c w r y z) := by
  obtain ⟨_,back⟩ := h
  have paint : BackedPaint s.U s.buttons (fun _ => S.clock.totalDim) s.G s.m (s.badge r y) :=
    ⟨_,_,_,hy,back,rfl⟩
  obtain ⟨_,_,r⟩ := paint.exists_carve hc w
  obtain ⟨_,f⟩ := r.mold
  refine ⟨_,_,k.carve f,?_⟩
  exact (add_sub_cancel ..).symm

end Salary

namespace Pin

variable {o : ι → Ribbon P.out S} (h : s.Pin o) [Stern.API]
include h

lemma active (c) (w : s.seed) : Stern.Active s.U s.G s.m c w :=
  let ⟨_,_,b⟩ := h.lit; Stern.API.active b c w

lemma salary_meet [WhAPI] (hc : c.up) (hz : s.Takes z) {y} (hy : 0 ≤ y) (a : Finset ι) :
    Salary w z (meet a fun i => s.badge (o i) y)
      (z (s.ord c w) + ∑ i ∈ a, s.bonus c w (o i) y z) := by
  classical
  have k := h.active c w
  induction a using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact .top k
  | @insert i a hi ih =>
    rw [Finset.sum_insert hi, meet_insert]
    convert Salary.inf k hz (h.bu hy hi) (.start k hc (h.beacon i) hy) ih using 1
    abel

omit [Stern.API] [Serre.Available] in
lemma slit_step {t d e b y} (v : s.Visible b y)
    (ht : 0 ≤ t) (hd : 0 < d) (he : 0 < e) (eq : t+d+e = s.H) :
    Twin s.station ((s.slit b y t).push (s.δ d))
      (s.slit b y t ⊓ Plate.pull ⊥ (s.δ e)) := by
  constructor
  · filter_upwards [v] with x vx using (h.cuff.stepPair vx ht hd he eq).2
  · filter_upwards [v] with x vx using (h.cuff.stepPair vx ht hd he eq).1

variable (tk : ∀ c (w : s.seed) d, Stern.Tick s.U s.G s.m c w (s.δ d))

include tk in
lemma cut {b y d e Z} {f : Z ⟶ s.ord c w} (v : s.Visible b y)
    (hd : 0 < d) (he : 0 < e) (sum : d + e ≤ s.H)
    (r : s.Rune b c w y (d+e) f) :
    ∃ X Y, ∃ g : X ⟶ _, ∃ j : Y ⟶ _,
      s.Rune b c w y d g ∧ s.Rune b c w y e j ∧ (s.V c).C.triCat.ext X Z Y := by
  have compat (u) : Compat s.station (s.δ u) :=
    .of_forall (slit_compat s.wa s.m s.H u)
  have ht := sub_nonneg.mpr sum
  obtain ⟨_,_,_,_,⟨m,n⟩,_,_,tri,-⟩ :=
    (h.active c w).step r (compat e) (compat d) (tk ..) (tk ..)
      (h.slit_step v ht he hd (by ring)) (h.slit_step v ht hd he (by ring))
  have shift {u} (hu : 0 < u) :
      s.slit b y (s.H-(d+e)+u) = (s.slit b y (s.H-(d+e))).push (s.δ u) :=
    plateS_add s.wa s.m s.H ht hu.le _ _
  rw [← shift he, show s.H - (d+e) + e = s.H - d by ring] at m
  rw [← shift hd, show s.H - (d+e) + d = s.H - e by ring] at n
  exact ⟨_,_,_,_,m,n,tri.ext⟩

variable [WhAPI] [Fintype ι]

lemma salary (hc : c.up) (hz : s.Takes z) {y} (hy : 0 ≤ y) :
    Salary w z (s.badge (Finset.univ.sup o) y)
      (z (s.ord c w) + ∑ i, s.bonus c w (o i) y z) :=
  (h.salary_meet hc hz hy _).twin (h.active c w) (h.joint_badge hy _).symm

include tk in
theorem quest (ord_same : ∀ c {w v : s.seed}, Oriel.Ordinary w → Oriel.Ordinary v →
    w.1.val.width = v.1.val.width → Nonempty (s.ord c w ≅ s.ord c v)) : s.Quest o where
  toPin := h
  active := h.active
  ord_same := ord_same
  record_full {c} hc w _ hy := by
    have hz : s.Takes (c := c) (fun _ => 0) := fun _ _ _ _ => (add_zero _).symm
    obtain ⟨_,_,r,-⟩ := h.salary (w := w) hc hz hy
    exact ⟨_,_,(s.rune_full ..).mpr r⟩
  cut hy := h.cut tk (h.joint_visible hy _)
  gross {c} hc _ hz w _ hy _ _ r :=
    (h.salary hc hz hy).value (h.active c w) hz ((s.rune_full ..).mp r)

end Pin

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
