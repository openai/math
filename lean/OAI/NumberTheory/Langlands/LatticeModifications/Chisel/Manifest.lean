module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.JoinJobs
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Tour presentation of a pose assay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel

open CategoryTheory.Langlands
open Gale Rates Filter _root_.Topology
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

section
variable {v : Venue l y} {Z : Finset ℕ} {ι κ : Type}
  {J : ι → LeafJob S.chassis} {J' : κ → LeafJob S.chassis}
  (t : Tour v Z J) (s : Tour v Z J')

private def join : Tour v Z (Sum.elim J J') where
  slot := Sum.elim t.slot s.slot
  side := Sum.elim t.side s.side
  color := Sum.elim t.color s.color
  label := Sum.elim t.label s.label

private lemma join_votes [Fintype ι] [Fintype κ] :
    (join t s).votes = t.votes + s.votes := by
  funext z b
  simp only [Pi.add_apply,Tour.votes,Fintype.sum_sum_type]
  rfl

private lemma join_routes (x) :
    (join t s).routes x = sumRoutes J J' (t.routes x) (s.routes x) := by
  funext i; cases i <;> rfl

private lemma join_inBounds {B B' : ℝ} {e}
    (ht : t.InBounds B e) (hs : s.InBounds B' e) :
    (join t s).InBounds (max B B') e where
  ordered
    | .inl i => ht.ordered i
    | .inr i => hs.ordered i
  norm_le
    | .inl i => (ht.norm_le i).trans (le_max_left ..)
    | .inr i => (hs.norm_le i).trans (le_max_right ..)
  label
    | .inl i => ht.label i
    | .inr i => hs.label i
  bounded x hx := fun
    | .inl i, a => (ht.bounded x hx i a).mono (le_max_left ..)
    | .inr i, a => (hs.bounded x hx i a).mono (le_max_right ..)

end

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)}

/-- Tour presentation. The bounds can depend on the allowed tier. -/
def Manifest (U : UFrame I) (D : ∀ i, Vox R p (C i))
    (e : ℕ → ∀ i, Set (r.poses A i)) (w : Arrays S A.slots)
    (L : I → Lab K) (c : ∀ i, r.poses A i → (D i).cuts (L i)) (m : I → ℝ) : Prop :=
  ∃ (ι : I → Type) (_ : ∀ i, Fintype (ι i)) (J : ∀ i, ι i → LeafJob S.chassis)
    (T : ∀ i, Tour (r.v i) A.slots (J i)),
    FastJobs U J ∧
    (∀ N, ∃ B, ∀ᶠ i in U.f, (T i).InBounds B (e N i)) ∧
    Tendsto (fun i => (T i).votes) U.f (𝓝 w) ∧
    (∀ i, ∏ j, (J i j).mass = m i) ∧
    (∀ i, ∃ P : Lab.Parts (L i) (fun j => (J i j).lab R),
      ∀ x, strum (D i) (J i) P ((T i).routes x) = c i x)

variable {e : ℕ → ∀ i, Set (r.poses A i)} {w w' : Arrays S A.slots} {L L' : I → Lab K}
  {c : ∀ i, r.poses A i → (D i).cuts (L i)}
  {c' : ∀ i, r.poses A i → (D i).cuts (L' i)} {m m' : I → ℝ}

lemma Manifest.mul (h : Manifest U D e w L c m) (h' : Manifest U D e w' L' c' m') :
    Manifest U D e (w+w') (fun i => (L i).prod (L' i))
      (fun i x => (D i).weave.mul (c i x) (c' i x)) (m * m') := by
  obtain ⟨ι,_,J,T,hj,hb,ht,hm,hc⟩ := h
  obtain ⟨κ,_,J',T',hj',hb',ht',hm',hc'⟩ := h'
  refine ⟨_,fun _ => inferInstance,_,fun i => join (T i) (T' i),hj.sum hj',?_,?_,?_,?_⟩
  · intro N
    obtain ⟨B,hB⟩ := hb N
    obtain ⟨B',hB'⟩ := hb' N
    refine ⟨max B B',?_⟩
    filter_upwards [hB,hB'] with i hi hi' using join_inBounds _ _ hi hi'
  · simp only [join_votes]
    exact ht.add ht'
  · intro i
    simp [Fintype.prod_sum_type,hm,hm']
  · intro i
    obtain ⟨P,hP⟩ := hc i
    obtain ⟨Q,hQ⟩ := hc' i
    exact ⟨sumParts (J i) (J' i) P Q, fun x => by rw [join_routes, strum_sum,hP,hQ]⟩

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

lemma Manifest.forecast [TourAPI] (h : Manifest U D e w L c m)
    {f : Fleet R p} (hs : f.SweepLaw.{u}) (hD : ∀ i, f.has (D i))
    (N : ℕ) (ε : ℝ) (he : 0 < ε) (B α : ℝ) (ha : α ∈ Set.Ioc 0 (1/4)) :
    ∀ᶠ i in U.f, ∀ H, 0 < H → ∀ P ∈ Set.Icc 0 (B * H), ∀ W, H ≤ W →
      ∀ T : Sb (win W ((D i).wire (L i))),
      Nonempty (Forecast (r.v i) A.slots
        (fun x => Rates.scan H α (fun s => gap (genTail W s (c i x)) T / m i))
        (e N i) w H P ε N) := by
  obtain ⟨ι,_,J,T,hj,hb,ht,hm,hc⟩ := h
  obtain ⟨_,hb⟩ := hb N
  obtain ⟨B',hb',δ,hd,hcv⟩ := converted hb ht hj N ε he B
  filter_upwards [hcv,hs hj ha.1 ha.2 hb'.le hd] with i hi sw
  obtain ⟨R,hR⟩ := hc i
  intro H hH P hP W hW g
  refine hi H hH P hP _ ha.1 _ _ (sw (hD i) _ R H W hH hW g) (fun x _ => ?_)
  apply congrArg (Rates.scan H α)
  funext s
  simp [strumFee, hm, hR]

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
