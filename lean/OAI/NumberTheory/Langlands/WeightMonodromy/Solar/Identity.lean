module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Ledger.Bureau
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.PadField

/-!
# License via ledger and pad
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Tensor Bose _root_.NumberField

variable {P : GField} {s t : Finset (FinPlace P)} {emb : ∀ v : FinPlace P, P →+* Cp v.p}

lemma license [ThreadAPI] [FreshAPI] [ScoreAPI] [ScoreBudgetAPI] [SheetAPI]
    (F : PadField t) (D : Ledger F.f emb)
    (hemb : ∀ v x, ‖emb v x‖ = v.toPlace.abv x)
    (sub : s ⊆ t) (ne : t.Nonempty) {b : FinPlace P} (hb : b ∉ t) :
    Nonempty (License P s emb) := by
  obtain ⟨O,m⟩ := D.bureau t ne hb
  refine ⟨{
    R := 𝓞 F.E
    O := O
    wt := m.wt
    here := fun v _ => D.station v
    eq := fun v hv => m.measured v (sub hv)
    pad := ?_
  }⟩
  intro A y L hL int house q v₀ hv
  let y' : A → 𝓞 P := fun a => ⟨_, int a⟩
  have int' (a) : IsIntegral ℤ (F.f (y a)) := (int a).map F.f.toIntAlgHom
  let o : A → 𝓞 F.E := fun a => ⟨_, int' a⟩
  refine ⟨o, Lab.ofFinite F.B, F.z,
    fun v _ t i => D.extendsEmb ⟨v,t⟩ (y i), ?_,
    fun j i w l => m.int _ j i w, ?_⟩
  · rw [m.center]
    refine Ledger.Certified.center (v := v₀) (fun k => ?_)
    exact (funext (fun a => D.extendsEmb ⟨v₀,k⟩ (y a))).symm ▸ hv

  · refine ⟨by linarith, ?_, ?_⟩
    · rintro ⟨a,j⟩
      rw [m.house]
      apply roof_le
      intro σ
      change ‖σ (F.f (y a) + F.z j)‖ ≤ _
      rw [map_add, Real.exp_add]
      refine (norm_add_le ..).trans
        ((add_le_add (house (σ.comp F.f) a) (F.bound σ j)).trans ?_)
      nlinarith [Real.add_one_le_exp L, Real.add_one_le_exp 2]
    · refine m.slot ne (fun v hv => ?_)
      obtain ⟨q,hq,mix⟩ := F.mix v hv
      refine ⟨q,hq,fun k => mix (D.g ⟨v,k⟩) ?_ (D.small _) A y'⟩
      intro x
      rw [D.extendsEmb]
      exact hemb _ _

theorem issue [ThreadAPI] [FreshAPI] [ScoreAPI] [ScoreBudgetAPI] [SheetAPI]
    [PadFieldAPI] [LedgerAPI] (infinite : ∀ P : GField, Infinite (FinPlace P)) :
    LicenseAPI := by
  classical
  constructor
  intro P s emb hemb
  have := infinite P
  let t := insert (Classical.arbitrary _) s
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset t
  obtain ⟨F⟩ := PadFieldAPI.obtain_field t
  obtain ⟨D⟩ := LedgerAPI.make F.f emb hemb
  exact license F D hemb (Finset.subset_insert ..) (Finset.insert_nonempty ..) hb

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
