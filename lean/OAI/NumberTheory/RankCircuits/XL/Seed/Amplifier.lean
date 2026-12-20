module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Palette

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology

lemma replica {G A B : Type*} [Group G] [Group A] [Group B]
    (f : G →* A) (g : G →* B) (sf : Function.Surjective f) (sg : Function.Surjective g)
    (h : ∀ x, f x = 1 ↔ g x = 1) :
    ∃ e : A ≃* B, ∀ x, e (f x) = g x := by
  have k (x y) : f x = f y ↔ g x = g y := by simpa [div_eq_one] using h (x/y)
  choose i hi using fun a ↦ sf a
  let r := g ∘ i
  have rf (x) : r (f x) = g x := (k ..).mp (hi _)
  have bij : Function.Bijective r :=
    ⟨fun _ _ e ↦ by simpa only [hi] using (k ..).mpr e, fun b ↦ by
      obtain ⟨x,rfl⟩ := sg b; exact ⟨_,rf x⟩⟩
  refine ⟨{ Equiv.ofBijective r bij with
    map_mul' := ?_
  }, rf⟩
  change ∀ a b, r _ = r a * r b
  intro a b
  obtain ⟨x,rfl⟩ := sf a
  obtain ⟨y,rfl⟩ := sf b
  rw [← map_mul,rf,rf,rf,map_mul]

lemma cyclic_of_phase {G : Type*} [Group G] {Q : Subgroup G} [Finite Q]
    {T : AddSubgroup Phase} (e : Q ≃* Multiplicative T) :
    Nat.card Q = Nat.card T ∧ ∃ τ, Subgroup.zpowers τ = Q := by
  have eqv := e.toEquiv.trans Multiplicative.toAdd
  let n := Nat.card T
  have : Finite T := Finite.of_equiv _ eqv
  have hn : 0 < n := Nat.card_pos
  obtain ⟨t,ht⟩ := e.surjective (Multiplicative.ofAdd ⟨twine n,
    (phase_iff T).mpr (by rw [show Nat.card T = addOrderOf (twine n) from
      (twine_order hn).symm]; exact addOrderOf_nsmul_eq_zero _)⟩)
  refine ⟨Nat.card_congr eqv, t.val, le_antisymm
    (Subgroup.zpowers_le.mpr t.prop) (fun g hg ↦ ?_)⟩
  obtain ⟨k,hk⟩ := twine_multiple hn ((phase_iff T).mp (e ⟨g,hg⟩).toAdd.prop)
  have eq : (⟨g,hg⟩ : Q) = t ^ k := e.injective (by
    rw [map_pow,ht]
    exact Multiplicative.toAdd.injective (Subtype.ext hk))
  exact ⟨k, by dsimp only; rw [zpow_natCast]; exact congrArg Subtype.val eq.symm⟩

namespace Hum
variable {K L : Type} [Field K] [NumberField K] (χ : Hum K)
  [Field L] [NumberField L]

def pitch (a : Emb K) : a.den →* Multiplicative χ.tones where
  toFun g := .ofAdd ⟨_,χ.tone g.prop⟩
  map_one' := Multiplicative.toAdd.injective (Subtype.ext (χ.one a))
  map_mul' g h := Multiplicative.toAdd.injective (Subtype.ext (χ.mul g.prop h.prop))

lemma pitch_surj (a : Emb K) : Function.Surjective (χ.pitch a) := fun x ↦
  let ⟨g,hg,e⟩ := χ.hits a x.toAdd
  ⟨⟨g,hg⟩, Multiplicative.toAdd.injective (Subtype.ext e)⟩

/-- Splitting field for the finite character. -/
structure Amplifies (i : K →+* L) (Q : Subgroup (Deck L)) : Prop where
  cover : Cover i Q
  iso : Nonempty (Q ≃* Multiplicative χ.tones)
  den (c : Emb L) : c.den = χ.hush (c.comp i)

lemma amplify :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : K →+* L)
      (Q : Subgroup (Deck L)), χ.Amplifies i Q := by
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  obtain ⟨L,f,n,b,e⟩ := Emb.nest _ (χ.hush_open a)
  obtain ⟨π,s⟩ := b.sender a.den.subtype (fun g ↦ b.sends_exists g.val (by
    rw [e]
    intro z hz
    apply (χ.hush_smul ..).mp
    rwa [show g.val • a = a from g.prop]))
  obtain ⟨i,ei,h⟩ := a.cover b (by rw [e]; exact fun _ h ↦ h.1) π s
  refine ⟨L, f, n, i, _, h, ?_, fun c ↦ ?_⟩
  · obtain ⟨u,_⟩ := replica π.rangeRestrict (χ.pitch a)
      π.rangeRestrict_surjective (χ.pitch_surj a) (fun g ↦ by
        rw [Subtype.ext_iff]
        change π g = 1 ↔ _
        rw [(s g).ker,e,← Multiplicative.toAdd.injective.eq_iff, Subtype.ext_iff]
        exact and_iff_right g.prop)
    exact ⟨u⟩
  · obtain ⟨t,rfl⟩ := b.trans c
    ext z
    rw [b.den_smul,e,Emb.smul_comp,ei,χ.hush_smul]

instance tones_finite : Finite χ.tones :=
  let ⟨_,_,_,_,_,h⟩ := χ.amplify
  Finite.of_equiv _ (h.iso.some.toEquiv.trans Multiplicative.toAdd)

lemma order_pos : 0 < χ.order := Nat.card_pos

lemma tones_iff {x : Phase} : x ∈ χ.tones ↔ χ.order • x = 0 := phase_iff _

lemma tones_knots : χ.tones = knots χ.order := by ext; rw [tones_iff,knots_iff χ.order_pos]

namespace Amplifies
variable {χ} {i : K →+* L} {Q : Subgroup (Deck L)} (h : χ.Amplifies i Q)
include h

section
omit [NumberField K]
lemma card : Nat.card Q = χ.order := (cyclic_of_phase h.iso.some).1

lemma cyclic : ∃ τ, Subgroup.zpowers τ = Q := (cyclic_of_phase h.iso.some).2

lemma glass {p} (g : χ.Pure p) : Glassy L p := fun t ht c ↦ by
  change _ ∈ c.den
  rw [h.den]
  exact g t ht _

end

lemma split (v : V K) (g : χ.Pure v.p) :
    Split i v ↔ χ.ping v = 0 := by
  obtain ⟨a,e⟩ := send (v := v) rfl
  obtain ⟨b,rfl⟩ := a.extend i
  have t := h.cover.split_post (h.glass g) b
  rw [e] at t
  rw [t,χ.ping_eq g.glass _ e]
  change _ ∈ b.den ↔ _
  rw [h.den]
  refine and_iff_right ?_
  change _ • b.comp i = b.comp i
  simpa only [e] using g.glass.fixes (b.comp i)

end Amplifies
end Hum
