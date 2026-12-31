module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Mantle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SingletonMix
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Hearth
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam

/-!
# Injecting an extra positive width
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Filter Spin
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  (t : Mantle s p) (bal : ∀ i, (p i).Balanced)
  {A D : I → Tokens} {m : I → Marker} {R : ℝ}

@[expose] def ExtendsBy (s : Station I) (A D : I → Tokens) (m : I → Marker) :=
  ∃ R, ∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (A i) (m i) ∧
    Supply.Box s.F (s.K i) R (D i) ∧ Disjoint (A i) (D i) ∧
    (s.K i).Before (D i) (m i).word

private theorem ker_once {B : Bench} {p : Lamp B} (h : p.Balanced)
    {X Y Z : B.N} {u : Mor (X ⊗ₒ Y) Z}
    {g : Coin B Y} {t}
    (b : Insert.Single p.cost u none t) (tg : Turned g) :
    p.ν (p.eye.map (spend u g)).ker.obj ≤ t := by
  obtain ⟨E,V,q,r,j,tp⟩ := tg
  have d := h.toGood.damage_coin b tp (.inl ⟨_,j⟩)
  rw [Lamp.damage,p.ν_coker,h.toGood.ν_ker,h.toGood.ν_eval,h.toGood.ν_eval,h.unit] at d
  rw [h.toGood.ν_ker,h.toGood.ν_eval,h.unit]
  linarith

include t bal in
private theorem ker_small (e : ExtendsBy s A D m) (g : Coins M D)
    (tg : ∀ i, Turned (g i)) :
    Tendsto (fun i => (p i).ν
        ((p i).eye.map (put M i (A i) (D i) (A i ∪ D i) (g i))).ker.obj / s.unit m i)
      s.U.f (𝓝 0) := by
  obtain ⟨v,hv⟩ := t.positive
  obtain ⟨R,hR⟩ := e
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun i =>
    h.trans_le (div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le), ?_⟩
  intro ε h
  obtain ⟨_,_,_,k⟩ := hv.checks R _ 1 (half_pos h) one_pos
  filter_upwards [k,hR] with i hi ⟨a,d,l,r⟩
  exact ((div_le_iff₀ ((s.s i).unit_pos _)).mpr
    (ker_once (bal i) (hi.insert a d l r) (tg i))).trans_lt (half_lt_self h)

variable (E : Battery M)

include bal in
private theorem annual (g : Coins M D) (i : I) (d : Disjoint (A i) (D i)) :
    ∃ f : Mat (M.R i) (M.bench i).A (post A E i) (post (fun j => A j ∪ D j) E i),
      len _ ((p i).eye.map (M.fire i f)).ker.obj =
        (p i).ν ((p i).eye.map (put M i (A i) (D i) (A i ∪ D i) (g i))).ker.obj *
          (M.bench i).rank (E i) := by
  let x := dial A E i
  let y := dial (fun j => A j ∪ D j) E i
  have ink := x.ink_paint y (D := fun _ => D i) (fun _ => g i) (fun _ => (deg_union d).symm)
  obtain ⟨w⟩ := (bal i).runs
  obtain ⟨seam,-⟩ := (ink.diagonal.arrow w).ker.incl
  have e (X) : len _ X = (p i).ν X := by
    rw [Lamp.ν,(bal i).factor,Lamp.deep,(bal i).dark,Mor.range_zero,one_mul,
      ← (len _).sb_add_quot (⊥ : Sb X), (len _).sb_bot,zero_add]
  refine ⟨x.paint y (D := fun _ => D i) (fun _ => g i) (fun _ => (deg_union d).symm),?_⟩
  rw [e, ← Lamp.ν_iso _ seam.iso,(bal i).toFull.mix_ν,Fintype.sum_unique]

include t bal in
private theorem map_small (e : ExtendsBy s A D m) {a : ℝ}
    (hE : Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) s.U.f (𝓝 a)) :
    ∃ f : Tape M (post A E) (post (fun i => A i ∪ D i) E),
      Tendsto (fun i => len _ (f.map p i).ker.obj) s.U.f (𝓝 0) := by
  choose g tg _ using fun i => turned_bank (t.furnished i).supply (M.bench i).S.bank_top
    (M.V i (D i))
  have loss := (ker_small t bal e g tg).mul hE
  rw [zero_mul] at loss
  obtain ⟨_,e⟩ := e
  have inh (i) : Nonempty (Mat (M.R i) (M.bench i).A (post A E i) (post (fun j => A j ∪ D j) E i)) :=
    ⟨0⟩
  obtain ⟨f,hf⟩ := s.U.eventually_exists.mp (e.mono (fun i h => annual bal E g i h.2.2.1))
  refine ⟨f,loss.congr' (hf.mono ?_)⟩
  intro i hi
  rw [← mul_assoc,div_mul_cancel₀ _ (show s.unit m i ≠ 0 from ((s.s i).unit_pos _).ne')]
  exact hi.symm

variable [Serre.Available.{0}]

open Cuisine

private lemma mealMap_monic {X Y : Batch M.N} (hx : Fits s.U p X) (hy : Fits s.U p Y)
    (f : Tape M X Y) (h : Tendsto (fun i => len _ (f.map p i).ker.obj) s.U.f (𝓝 0)) :
    (mealMap s.U p f).Monic := by
  let P := plan s.U p
  let A := P.obj _ hx
  let B := P.obj _ hy
  have m : (P.map A B (f.map p)).Monic := by
    rw [Mor.monic_iff_ker, ← P.sub_ker]
    have tr : P.Transfers _ _ := UFrame.ranked_transfers _ _
    exact (len_faithful _).sb_eq_zero.mp (tendsto_nhds_unique (tr.sb ..) h)
  have := (((P.totalIso _ hx).hom_monic.seq m).seq (P.totalIso _ hy).inv_monic)
  rwa [← P.totalMap_hom _ _ hx hy, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at this

include t bal in
theorem insert_post (e : ExtendsBy s A D m) {a : ℝ}
    (hE : Tendsto (fun i => s.unit m i * (M.bench i).rank (E i)) s.U.f (𝓝 a))
    (ha : Fits s.U p (post A E)) (hb : Fits s.U p (post (fun i => A i ∪ D i) E)) :
    ∃ f : Tape M (post A E) (post (fun i => A i ∪ D i) E), (mealMap s.U p f).Monic := by
  obtain ⟨f,h⟩ := map_small t bal E e hE
  exact ⟨f,mealMap_monic ha hb f h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
