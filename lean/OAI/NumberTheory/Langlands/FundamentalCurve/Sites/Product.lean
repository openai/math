module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Fiber

/-!
# Spreading after product with time
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}
variable {S T : Type} {G H K J : Type}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group J] [TopologicalSpace J]
variable {σ : Sheeting G S} {τ : Sheeting K T} {s : S} {t : T}
variable {i : H →ₜ* G} {k' : J →ₜ* K}
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]

namespace CrossSection

variable (c : CrossSection σ s)

/-- Spread is characterized by normalized action on transversals. -/
theorem spread_iff [IsTopologicalGroup G] (p : IsSheetStab σ s i)
    (ρ : FrameRep H ι) (V : SheetRep σ ι) :
    V = c.spread p ρ ↔ V.fiber p = ρ ∧ ∀ t, V.mat (c.rep t) s = 1 := by
  constructor
  · rintro rfl
    refine ⟨fiber_spread .., fun t => ?_⟩
    have e : c.back p (c.rep t) s = 1 :=
      p.isEmbedding.injective (by simp [back_val, rep_self, send])
    change ρ _ = _
    simp [e]
  · rintro ⟨rfl,h⟩
    exact SheetRep.ext fun g t => by simpa [h] using (c.spread_fiber p V g t).symm

end CrossSection


abbrev Sheeting.withTime (σ : Sheeting G S) (K : Type) [Group K] [TopologicalSpace K] :
    Sheeting (G × K) S := σ.comp (.fst _ _)

theorem SheetTransitive.withTime (tr : SheetTransitive σ)
    (K : Type) [Group K] [TopologicalSpace K] : SheetTransitive (σ.withTime K) :=
  ⟨tr.1, fun s t => (tr.2 s t).imp' (fun g => (g,1)) (fun _ h => h)⟩

theorem IsSheetStab.withTime (p : IsSheetStab σ s i)
    (K : Type) [Group K] [TopologicalSpace K] :
    IsSheetStab (σ.withTime K) s (i.prodMap (.id K)) where
  isEmbedding := p.isEmbedding.prodMap .id
  fixes h := p.fixes h.1
  mem := by
    rintro ⟨g,x⟩ h
    obtain ⟨y,hy⟩ := p.mem (g := g) h
    exact ⟨(y,x), Prod.ext hy rfl⟩

def SheetRep.noTime (V : SheetRep (σ.withTime K) ι) : SheetRep σ ι :=
  V.pull (.inl _ _)

namespace CrossSection

variable (c : CrossSection σ s)

def withTime (K : Type) [Group K] [TopologicalSpace K] :
    CrossSection (σ.withTime K) s where
  rep t := (c.rep t, 1)
  rep_self := Prod.ext c.rep_self rfl
  send := c.send

theorem withTime_back (p : IsSheetStab σ s i) (g : G) (x : K) (t) :
    (c.withTime K).back (p.withTime K) (g,x) t = (c.back p g t,x) := by
  apply (p.withTime K).isEmbedding.injective
  rw [back_val]
  apply Prod.ext
  · exact (c.back_val p g t).symm
  · change 1⁻¹ * x * 1 = x
    simp


variable [IsTopologicalGroup G] [IsTopologicalGroup K]

theorem withTime_mat (p : IsSheetStab σ s i) (ρ : FrameRep (H × K) ι)
    (g : G) (x : K) (t) :
    ((c.withTime K).spread (p.withTime K) ρ).mat (g,x) t = ρ (c.back p g t,x) :=
  congrArg ρ (c.withTime_back ..)

theorem spread_noTime (p : IsSheetStab σ s i) (ρ : FrameRep (H × K) ι) :
    ((c.withTime K).spread (p.withTime K) ρ).noTime =
      c.spread p (ρ.comp (.inl _ _)) :=
  SheetRep.ext fun g t => c.withTime_mat p ρ g 1 t

/-- Representations on product extending a fixed spread are literally
spreads from extensions at the fiber. -/
theorem noTime_eq (p : IsSheetStab σ s i) (ρ : FrameRep H ι)
    (V : SheetRep (σ.withTime K) ι) :
    V.noTime = c.spread p ρ ↔
      ∃ ρ' : FrameRep (H × K) ι, ρ'.comp (.inl _ _) = ρ ∧
        V = (c.withTime K).spread (p.withTime K) ρ' := by
  constructor
  · rw [spread_iff]
    rintro ⟨e,h⟩
    exact ⟨V.fiber (p.withTime K), e, (spread_iff ..).mpr ⟨rfl,h⟩⟩
  · rintro ⟨ρ',rfl,rfl⟩
    exact spread_noTime ..

end CrossSection


namespace FrameRep

/-- Actions of K commuting with the representation. -/
def Commutes (ρ : FrameRep G ι) (a : FrameRep K ι) : Prop :=
  ∀ g x, ρ g * a x = a x * ρ g

def extend (ρ : FrameRep G ι) (a : FrameRep K ι) (h : ρ.Commutes a) :
    FrameRep (G × K) ι where
  toFun p := ρ p.1 * a p.2
  continuous_toFun := (ρ.continuous.comp continuous_fst).mul
    (a.continuous.comp continuous_snd)
  map_one' := by simp
  map_mul' x y := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (ρ y.1),
      h, mul_assoc, mul_assoc]

theorem extend_inl (ρ : FrameRep G ι) (a : FrameRep K ι) (h : ρ.Commutes a) :
    (ρ.extend a h).comp (.inl _ _) = ρ :=
  DFunLike.ext _ _ fun g => by change ρ g * a 1 = ρ g; simp

theorem inl_commutes (τ : FrameRep (G × K) ι) :
    Commutes (τ.comp (.inl _ _)) (τ.comp (.inr _ _)) := by
  intro g x
  change τ (g,1) * τ (1,x) = τ (1,x) * τ (g,1)
  rw [← map_mul, ← map_mul]; simp


def extensions (ρ : FrameRep G ι) :
    {a : FrameRep K ι // ρ.Commutes a} ≃
      {τ : FrameRep (G × K) ι // τ.comp (.inl _ _) = ρ} where
  toFun a := ⟨ρ.extend a.val a.property, ρ.extend_inl ..⟩
  invFun τ := ⟨τ.val.comp (.inr _ _),
    fun g x => by
      have e := inl_commutes τ.val
      rw [τ.property] at e
      exact e g x⟩
  left_inv a := Subtype.ext (DFunLike.ext _ _ fun x => by
    change ρ 1 * a.val x = a.val x
    simp)
  right_inv := by
    rintro ⟨τ,rfl⟩
    exact Subtype.ext (DFunLike.ext _ _ fun p => by
      change τ (p.1,1) * τ (1,p.2) = τ p
      rw [← map_mul]; simp)

end FrameRep
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
