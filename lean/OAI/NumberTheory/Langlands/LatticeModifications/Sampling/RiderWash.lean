module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage.Wash

/-! # Upper-stage endpoint of a family of low riders -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra

variable {p : Face H}

/-- Charted upper-stage specialization over a face. -/
structure SprayTip (f : I → (p.A ⟶ F.ring)) where
  z : Y.special.space T.AO
  eq : p.point (T.stub f) = Y.spIncl.app z
  within : ∀ q, point z q ∈ s.set

lemma Desk.tip (k : Desk P Z B N) {f : I → (p.A ⟶ F.ring)}
    (hz : ∀ᶠ i in U.f, p.point (f i) ∈ Z) : Nonempty (SprayTip T (p := p) f) := by
  have h := tint_ultra T p.x f (family f ≫ U.ult _ ≫ T.vW) (fun _ => rfl) hz
  obtain ⟨z,e⟩ := trace_tint k.sealable.defines k.clings p.x h (T.stub f) (by
    intro x hx
    apply T.frac_inj
    change T.frac (T.reduce (U.cls (fun i => f i x))) = _
    rw [map_zero,T.reduce_eq,T.spec_zero_iff]
    change T.lustre.n _ < Real.exp (-0) at hx
    rw [neg_zero,Real.exp_zero] at hx
    exact hx)
  exact ⟨z.val,e.symm,(mem_red_iff _).mp z.property⟩


lemma Workshop.tip (w : Workshop W ct P Z B N ℓ m u) (y : I → Rider W ct ℓ p)
    (low : ∀ᶠ n in U.f, u (y n).site < m) :
    Nonempty (SprayTip T (p := p) (fun n => (y n).lift)) := by
  apply w.toDesk.tip
  filter_upwards [low] with n h
  rw [(y n).eq]
  exact w.loc.located (y n).has h

namespace SprayTip

variable {T} {f : I → (p.A ⟶ F.ring)} (t : SprayTip T (p := p) f)
         {n} (proper : H.Proper n)

lemma wash : T.Wash (Y.spIncl.app t.z) (fun i => p.point (f i)) := by
  rw [← t.eq]
  exact T.wash_map ..

include proper

lemma field {K : Type} [Field K] [Algebra R.k K] (g : T.AO ⟶ CommAlgCat.of R.k K)
    {j} (h : j ≤ d) :
    point t.z (primeMap g ⊥) ∈ (H.step j).set ↔
      ∀ i : Fin d, i.val < j → g (T.stub f (p.wire.val i)) = 0 := by
  rw [←point_map g _ ⊥]
  exact p.wire.cut proper (f := T.stub f ≫ g)
    (by rw [Y.space.map_comp,Y.spIncl.naturality,←t.eq]; rfl)
    (by rw [point_map]; exact t.within _) h


lemma front {j} (h : j ≤ d) :
    point t.z ⊥ ∈ (H.step j).set ↔
      ∀ i : Fin d, i.val < j → T.stub f (p.wire.val i) = 0 := by
  have bot : primeMap T.oκ ⊥ = ⊥ := by
    ext x; exact map_eq_zero_iff _ T.frac_inj
  rw [←bot,t.field proper T.oκ h]
  exact forall₂_congr fun _ _ => map_eq_zero_iff _ T.frac_inj

/-- The front edge: through current cut, not next. -/
def Edge (i : Fin d) : Prop :=
  point t.z ⊥ ∈ (H.step i).set ∧ point t.z ⊥ ∉ (H.step (i.val+1)).set

lemma edge {i : Fin d} {a} (ha : N.Level i.val a)
    (sees : ∀ᶠ n in U.f, ∀ j, p.sight (f n) j ≤ Real.exp (-a j))
    (next : Tendsto (fun n => p.sight (f n) i) U.f (nhds 1)) :
    t.Edge i := by
  constructor
  · exact (t.front proper ha.num).mpr fun j hj => T.drip_zero (a := fun n => f n _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (ha.pos hj))) (sees.mono fun _ h => h j)
  intro h
  exact T.drip_nz (a := fun n => f n _) next ((t.front proper i.isLt).mp h i (by omega))


lemma burn {i : Fin d} (e : t.Edge i)
    (lt : ∀ᶠ n in U.f, p.sight (f n) i < 1) :
    point t.z (primeMap T.oL ⊥) ∈ (H.step (i.val+1)).set := by
  refine (t.field proper T.oL i.isLt).mpr fun j hj => ?_
  rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with l|l
  · rw [((t.front proper i.isLt.le).mp e.1 j l),map_zero]
  obtain rfl := Fin.ext l
  rw [show T.stub f _ = T.drip _ from rfl,T.residue_drip]
  exact U.cls_eq.mpr (lt.mono fun _ h => F.residue_eq_zero.mpr h)

omit proper [MulAction R.JAll X] in
lemma shadow (x : Rider W ct ℓ p)
    (red : ∀ n, f n ≫ F.red = x.lift ≫ F.red) :
    point t.z ⊥ ⤳ point x.root.pt ⊥ := by
  have s : Y.special.space.map T.oL t.z = Y.special.space.map (fromBase _) x.root.pt := by
    apply Y.spIncl_injective
    rw [Y.spIncl.naturality,Y.spIncl.naturality,← x.residue,← t.eq]
    change Y.space.map _ (Y.space.map _ _) = Y.space.map _ (Y.space.map _ _)
    rw [←Y.space.map_comp,←Y.space.map_comp,T.oL_stub _ _ red]
  have e : point t.z (primeMap T.oL ⊥) = point x.root.pt ⊥ := by
    rw [← point_map T.oL _ ⊥,s,point_map,Subsingleton.elim (primeMap (fromBase _) ⊥) ⊥]
  rw [← e]
  exact ((PrimeSpectrum.le_iff_specializes ..).mp bot_le).map (continuous_point _)

end SprayTip
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
