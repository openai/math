module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Targeting
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Lane.TollLane

/-! Pairing skiffs across lane words. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured N] [Measured C] [TensorMeasured C]

variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open scoped Classical
variable {I Λ : Type} {x : I → C}


namespace Skiff

variable [PhaseLaws] {Y : C} {t : Sheet S Y} {w v : Tree} {τ : BaseToll Λ}
variable {n : ℤ}

structure Link (a : Skiff τ w s n) (b : Skiff τ v t n)
    (k : Skiff τ (w.pair v) (s.tensor t) n) : Prop where
  pair : (a.a.pre (readout (Lane.fst w v))).Pair (b.a.pre (readout (Lane.snd w v))) k.a
  wind x y : k.wind x y =
    a.wind (x ∘ Lane.fst w v) (y ∘ Lane.fst w v) ⊗ₐ
      b.wind (x ∘ Lane.snd w v) (y ∘ Lane.snd w v)
  slide l x y : k.slide l x y =
    a.slide (l ∘ Sum.inl) (x ∘ Lane.fst w v) (y ∘ Lane.fst w v) ⊗ₐ
      b.slide (l ∘ Sum.inr) (x ∘ Lane.snd w v) (y ∘ Lane.snd w v)

variable {a : Skiff τ w s n} {b : Skiff τ v t n} {k : Skiff τ (w.pair v) (s.tensor t) n}

omit [Space C] [SpaceTensor C] [Wired S] [Division] [TorsionData] [UnaryLaws] in
lemma linked [SpaceTensor N] {W : Bank N} (h : W.Deep)
    (ha : a.back W) (hb : b.back W) :
    ∃ k, Link a b k ∧ k.back W := by
  obtain ⟨m,hp,hm⟩ := (ha.pre (readout (Lane.fst w v))).pair
    (hb.pre (readout (Lane.snd w v))) h

  exact ⟨⟨m,hp.iso (a.iso.pre _) (b.iso.pre _),_,
    fun l x y => a.slide (l ∘ Sum.inl) (x ∘ Lane.fst w v) (y ∘ Lane.fst w v) ⊗ₐ
      b.slide (l ∘ Sum.inr) (x ∘ Lane.snd w v) (y ∘ Lane.snd w v),
    hp.drives Lane.unit a.gust b.gust,
    fun l => hp.drives (Lane.split τ l) (a.spin _) (b.spin _)⟩,
    ⟨hp,fun _ _ => rfl,fun _ _ _ => rfl⟩,hm⟩

omit [Measured N]
lemma Link.scene [LengthComplete C] (h : Link a b k)
    {d e f} (ha : a.Emits d) (hb : b.Emits e) (hk : k.Emits f) :
    Scene.Pair d e f where
  slide l x y := by rw [ha.2.2.2.2,hb.2.2.2.2,hk.2.2.2.2,h.slide]
  product p := by
    refine Ribbon.Product.down ?_ (ha.2.2.1 _) (hb.2.2.1 _) (hk.2.2.1 p)
    exact (h.pair.mixes (a.iso.pre _) (b.iso.pre _)).mul p


omit [Space C] [SpaceTensor C] [Wired S] [Division] [TorsionData] [UnaryLaws] [Abel N] in
lemma Link.shields (h : Link a b k) {A B U}
    (ha : a.Shields A) (hb : a.Shields B) (hu : b.Shields U) :
    k.Shields (B.tensor U ⊔ A.tensor ⊤) := by
  constructor
  · intro x y
    rw [h.wind, Mor.push_sup,Sb.push_tensor,Sb.push_tensor]
    exact sup_le_sup (Sb.tensor_mono (hb.1 ..) (hu.1 ..)) (Sb.tensor_mono (ha.1 ..) le_top)
  · intro l x y
    rw [h.slide,Mor.push_sup,Sb.push_tensor,Sb.push_tensor]
    exact sup_le_sup (Sb.tensor_mono (hb.2 ..) (hu.2 ..)) (Sb.tensor_mono (ha.2 ..) le_top)

variable [NeZero n] [LengthComplete C] [Degree.EnergyAPI.{0}] [MixtureLaw] [SwayLaw]
omit [Abel N] in
lemma Link.duet (h : Link a b k) (p) :
    Duet (Sb.pair X Y)
      (a.a.room.par n (p ∘ Lane.fst w v)) (b.a.room.par n (p ∘ Lane.snd w v))
      (k.a.room.par n p) :=
  (h.pair.mixes (a.iso.pre _) (b.iso.pre _)).duet n p

end Skiff

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
