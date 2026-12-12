module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.ShellRealization
public import OAI.NumberTheory.Transcendence.Modularity.Pat.ShellSlots
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBox

/-!
# Global test realization and statistics assembly

Use the dimension formula (`BoxDimension`) to identify clipped
counts with signed counts of actual box tests:
these have product inner representation over the finite slots,
and group a box in the restricted product.

Thus signed global statistics imply statistics for panels, by the
clipping argument.

Also realize the Iwahori restriction, giving the Mazur service node
(no sign clipping needed).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

namespace Pat
open Filter GLq

class BoxDimension : Prop where
  eigen (t : LocalTests ℂ) (h : Test.Standard K t) (e : Entry)
    (s : ∀ q, Set (GLq q × ℂ)) (ae : ∀ᶠ q in cofinite, s q = ∅) :
    Module.finrank ℂ ((Test.box K t h).Eigen e.gl (Test.singleConstraints K s)) =
      ∏ᶠ q, Module.finrank ℂ ((t q).Eigen (e.loc q) (s q))

variable {p q : Primes} {P : Panel} {C : Mask}
variable {A : Type} [CommRing A] {t : LocalTests A} {s : Signs}

lemma constrain (p : Primes) (s : Signs) (e : Entry) :
    constraints p s e = Test.singleConstraints K (fun q => slot p q (s q) e) := by
  ext z
  constructor
  · rintro ⟨q, ne, rfl⟩
    exact Set.mem_iUnion.mpr ⟨q, _, ⟨ne, rfl⟩, rfl⟩
  · intro h
    obtain ⟨q, _, ⟨ne, rfl⟩, rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨q, ne, rfl⟩

namespace Slots
variable (h : Slots p t s)

include h

lemma standard : Test.Standard K t :=
  (Test.standard_iff co_K).mpr h.ae

def box : Test A GLAd :=
  Test.box K t h.standard

lemma single_iw (ne : s q ≠ 0) {g} (hg : g ∈ I q) :
    R.single K q g ∈ h.box.ker :=
  Test.single_mem_box_ker _ (by rw [h.iw q ne, Test.triv_ker]; exact hg)

lemma signed : Signed p h.box s where
  finite := h.finite
  sign := h.sign
  odd := h.odd
  tame := h.tame
  tidy := by
    intro g hg
    rw [GLAd.mem_Kp]
    intro q
    have hq := (Test.mem_box_H h.standard).mp hg q
    rw [Nat.Prime.factorization_pow p.prop]
    obtain rfl | ne := eq_or_ne q p
    · simpa using h.tidy hq
    · rw [Finsupp.single_eq_of_ne (fun e => ne (Subtype.ext e)), Kp_zero]
      exact h.le_K q hq
  iw _ ne _ hg := h.single_iw ne hg
  conj q ne x := by
    have mem := (Test.mem_box_H h.standard).mp x.prop q
    rw [h.iw q ne] at mem
    change x.val q ∈ I q at mem
    have nm : (W q)⁻¹ * x.val q * W q ∈ I q := by
      simpa using ((Subgroup.mem_normalizer_iff.mp (inv_mem (W_normal q))) _).mp mem
    obtain ⟨he, one⟩ := h.box.mem_ker.mp (h.single_iw ne (mul_mem nm (inv_mem mem)))
    refine ⟨⟨_, he⟩ * x, ?_, by rw [map_mul, one, one_mul]⟩
    apply RestrictedProduct.ext
    intro l
    obtain rfl | nl := eq_or_ne l q
    · simp [GLAd.single, mul_assoc]
    · simp [GLAd.single, nl]

lemma box_room {B : Primes → ℕ} {Q : Finset Primes} {D : Type} [CommRing D]
    {f : A →+* D}
    (ker : ∀ g : GLAd, (∀ q, q ∉ Q → g q ∈ Kp q (B q)) →
      (∀ q ∈ Q, g q ∈ I q) → ∀ q, g q ∈ ((t q).map f).ker) :
    Room B Q (h.box.map f) := by
  intro g hg hi
  rw [box, Test.map_box]
  exact Test.mem_box_ker _ (ker g hg hi)

lemma box_map_eq {u : LocalTests A} {s' : Signs} (k : Slots p u s')
    {B : Type} [CommRing B] {f : A →+* B}
    (e : ∀ q, (t q).map f = (u q).map f) :
    h.box.map f = k.box.map f := by
  rw [box, box, Test.map_box, Test.map_box]
  congr 1
  exact funext e

lemma identifies [BoxDimension] (f : A →+* ℂ)
    (iso : ∀ q, ((t q).map f).IsIso (clip (C q) (P q)))
    (eq : signs p C P = s) :
    signedMult p (h.box.map f) s = clipped p C P := by
  funext e
  have ae : ∀ᶠ q in cofinite, slot p q (s q) e = ∅ :=
    (show ∀ᶠ q in cofinite, s q = 0 from h.finite).mono
      (fun q hq => by rw [hq, slot_zero])
  rw [box, Test.map_box, signedMult, constrain]
  subst s
  exact (BoxDimension.eigen _ _ _ _ ae).trans
    (finprod_congr fun q => (iso q).eigen _ _)

end Slots

attribute [local irreducible] Slots.box models signs

lemma identifies_models [BoxDimension] (C : Mask) (h : P.Good p) :
    signedMult p ((slots_models C h).box.map (oToC p)) (signs p C P) = clipped p C P :=
  (slots_models C h).identifies _ (models_iso p C P) rfl

private lemma global_count [GlobalStats] {ρ : Res p} (hρ : ρ.Good)
    {t u : Test (OBar p) GLAd} {s₁ s₂ : Signs}
    (hs : s₁ = s₂)
    (ht : Signed p t s₁) (hu : Signed p u s₂)
    (e : t.map (IsLocalRing.residue _) = u.map (IsLocalRing.residue _)) :
    Paired ρ (signedMult p (t.map (oToC p)) s₁) (signedMult p (u.map (oToC p)) s₂) := by
  subst s₂; exact GlobalStats.counts hρ ht hu e

theorem Counts.assemblyStep [BoxDimension] [ClipLaws] [GlobalStats] : Counts where
  paired hρ _ _ h h' agree := by
    refine paired_shell hρ h h' agree ?_
    intro C
    rw [← identifies_models C h, ← identifies_models C h']
    exact global_count hρ (signs_agree C agree) (slots_models C h).signed
      (slots_models C h').signed
      ((slots_models C h).box_map_eq _ (models_agree C agree))

attribute [local irreducible] twSlots

theorem PanelTraces.assemblyStep [BoxDimension] [ClipLaws] [GlobalStats] : PanelTraces where
  traces {p _} hρ {P} h := by
    obtain ⟨B, ae, level⟩ := models_level h
    filter_upwards [largeCoeff_fd p, base_exists h] with F fd exists_base
    obtain ⟨L, stats⟩ := GlobalStats.traces hρ F B ae
    refine ⟨L, fun {Q} hf {_ _} _ a b w => traces_shell hρ h hf ?_⟩
    intro C
    obtain ⟨u, base⟩ := exists_base C
    have slots := (base.slots h).twSlots a b hf
    have room : Room B Q (slots.box.map Lambda.aug.toRingHom) :=
      slots.box_room fun _ out ins q =>
        base.tw_kernel a b (ins q) (fun hq => level C q (out q hq))
    exact (stats hf.notMem _ room _ slots.signed w).congr fun χ e _ _ =>
      congrFun (slots.identifies _ (base.tw_iso a b χ) (signs_tw a b hf χ)) e

/-! ### Iwahori change -/

private structure OnMeet (v w : Test A (GLq q)) : Prop where
  n : v.n = w.n
  val (x hx hy i j) : v.ρ ⟨x, hx⟩ i j = w.ρ ⟨x, hy⟩ (Fin.cast n i) (Fin.cast n j)

lemma box_iw {u : LocalTests A} {s' : Signs} (h : Slots p t s) (k : Slots p u s')
    (ht : t q = Test.triv _ (co_K q)) (hu : u q = Test.triv _ (co_I q))
    (away : ∀ l, l ≠ q → t l = u l) :
    h.box.iwRestrict q = k.box := by
  rw [Slots.box, Slots.box]
  have each (l) : OnMeet (t l) (u l) := by
    obtain rfl|ne := eq_or_ne l q
    · rw [ht, hu]
      exact ⟨rfl, by intros; rw [Test.triv_ρ, Test.triv_ρ]; rfl⟩
    · rw [away l ne]
      exact ⟨rfl, by intros; rfl⟩
  have nr := fun l => (each l).n
  refine Test.ext ?_ (Test.box_n_congr h.standard k.standard nr) ?_
  · ext g
    rw [Test.iwRestrict_mem, Test.mem_box_H, Test.mem_box_H]
    constructor
    · rintro ⟨hg, hi⟩ l
      obtain rfl|ne := eq_or_ne l q
      · rw [hu]; exact hi
      · rw [← away l ne]; exact hg l
    · intro hg
      have hi := hg q
      rw [hu] at hi
      refine ⟨fun l => ?_, hi⟩
      obtain rfl|ne := eq_or_ne l q
      · rw [ht]; exact K0_le _ 1 hi
      · rw [away l ne]; exact hg l
  · intro g hg i j
    rw [Test.iwRestrict_ρ]
    exact Test.box_ρ_congr h.standard k.standard nr (fun l => (each l).val _ _ _) i j

lemma box_sph (h : Slots p t s) (ht : t q = Test.triv _ (co_K q)) {g} (hg : g ∈ K q) :
    GLAd.single q g ∈ h.box.ker := by
  rw [Slots.box]
  exact Test.single_mem_box_ker _ (by rw [ht, Test.triv_ker]; exact hg)

lemma unsigned (z : Test ℂ GLAd) (hs : s = 0) (e : Entry) :
    signedMult p z s e = z.mult e.gl := by
  have : constraints p s e = ∅ := by simp [constraints, hs]
  rw [signedMult, this, Test.eigen_empty, finrank_top]
  rfl

lemma realizes [BoxDimension] (C : Mask) (h : P.Good p) (b : P.Basic) (e) :
    P.mult p e = ((slots_models C h).box.map (oToC p)).mult e.gl := by
  rw [← clipped_basic C b, ← identifies_models C h]
  exact unsigned _ (signs_basic p C b) e

theorem Realization.assemblyStep [BoxDimension] : Realization where
  realize {P p q} ne h b sph := by
    let C : Mask := fun _ => false
    have here := slots_models C h
    have h' := h.set ne Probe.iw_good
    have other := slots_models C h'
    have hq := models_sph p C sph
    have eq : here.box.iwRestrict q = other.box := by
      refine box_iw here other hq ?_ (fun l nl => ?_)
      · rw [models, P.set_self, Probe.iw, clip_basic, Test.model_triv]
      · rw [models, models, P.set_ne nl]
    exact ⟨here.box, here.signed.tidy, fun _ => box_sph here hq, realizes C h b,
      fun e => by rw [eq]; exact realizes C h' (b.set Probe.iw_basic) e⟩

end Pat
end OAI.NumberTheory.Transcendence.Modularity
