module

public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.Place.OfEmb
public import OAI.NumberTheory.Langlands.PlacesCompletion
public import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.PlacesGalois

/-! Twisting rational loc to a compatible family of finite-level specifications. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc

variable {p : Place ℚ} (g : ClosureHom ℚ p.Comp) (F : GField)

theorem base : g.base = algebraMap ℚ _ := Subsingleton.elim ..

theorem dense : DenseRange g.base := by rw [base]; exact p.denseRange

@[expose] def emb := g.bar.comp F.emb

@[expose] def place : Place F := Place.ofEmb (emb g F)

theorem emb_base (x) :
    emb g F (algebraMap ℚ F x) = algebraMap p.Comp _ (g.base x) := by
  rw [emb, RingHom.comp_apply, ← g.commutes]
  congr 1
  exact DFunLike.congr_fun (Subsingleton.elim (F.emb.comp (algebraMap ℚ F)) (algebraMap ℚ _)) x

theorem restrict : (place g F).restrict (algebraMap ℚ F) = p :=
  Place.ext fun x => by
    rw [place, Place.abv_restrict, Place.abv_ofEmb, emb_base, norm_algebraMap'',base,p.norm_algebraMap]

theorem emb_proj (τ : AbsGal p.Comp) (x : F) :
    emb g F (F.proj (g.galMap τ) x) = τ (emb g F x) := by
  rw [emb, RingHom.comp_apply, F.emb_proj, g.bar_galMap]
  rfl

@[expose] def twist (σ : AbsGal ℚ) : ClosureHom ℚ p.Comp := g.comp (.auto σ⁻¹)

theorem place_twist (σ) : place (twist g σ) F = F.proj σ • place g F :=
  Place.ext fun x => by
    rw [place, place, Place.abv_ofEmb, Place.abv_smul, Place.abv_ofEmb]
    change ‖g.bar (σ⁻¹ (F.emb x))‖ = _
    rw [← F.emb_proj, map_inv]; rfl

theorem tighten (S : GField → Set (AbsGal ℚ)) (hc : ∀ F, IsClosed (S F))
    (hn : ∀ F, (S F).Nonempty) (hm : Antitone S) : ∃ σ, ∀ F, σ ∈ S F :=
  let ⟨σ,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hm.directed_ge hn (fun _ => (hc _).isCompact) hc
  ⟨σ,Set.mem_iInter.mp h⟩

theorem exists_place (p : Place ℚ) (v : ∀ F : GField, Place F)
    (base : ∀ F, (v F).restrict (algebraMap ℚ F) = p)
    (res : ∀ {F E} (h : F ≤ E), (v E).restrict (LField.incl h) = v F) :
    ∃ g : ClosureHom ℚ p.Comp, ∀ F, place g F = v F := by
  let S (F : GField) := {σ | place (twist p.loc σ) F = v F}
  suffices ∃ σ, ∀ F, σ ∈ S F from let ⟨_,h⟩ := this; ⟨_,h⟩
  apply tighten
  · intro F
    simp only [S, place_twist]
    exact (({k : F.G | k • place p.loc F = v F}).toFinite.isClosed).preimage F.continuous_proj
  · intro F
    obtain ⟨k,hk⟩ := Place.exists_smul_eq ((restrict p.loc F).trans (base F).symm)
    obtain ⟨σ,rfl⟩ := F.surjective_proj k
    exact ⟨σ,(place_twist ..).trans hk⟩
  · intro F E h σ
    simp only [S, place, Set.mem_ofPred_eq]
    intro he
    rw [← res h, ← he, Place.restrict_ofEmb]
    congr 1
    ext x
    simp [emb]

end OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc
