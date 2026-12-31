module

public import OAI.NumberTheory.Langlands.Sb.Prod
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Direct sum of scored flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac RankMetric

variable {C : Ac} [Abel C] [Measured C] {X Y : C}

theorem Sb.rk_prod (S : Sb X) (T : Sb Y) : rk (S.prod T) = rk S + rk T :=
  (len C).sb_prod ..

theorem Sb.continuous_prod :
    Continuous (fun p : Sb X × Sb Y => p.1.prod p.2) :=
  (bip.fst.continuous_pull.comp continuous_fst).inf (bip.snd.continuous_pull.comp continuous_snd)

theorem Sb.tendsto_prod {ι : Type*} {S : Sb X} {T : Sb Y}
    {l : Filter ι} {f : ι → Sb X} {g : ι → Sb Y}
    (hf : Filter.Tendsto f l (nhds S)) (hg : Filter.Tendsto g l (nhds T)) :
    Filter.Tendsto (fun i => (f i).prod (g i)) l (nhds (S.prod T)) :=
  (continuous_prod.tendsto _).comp (hf.prodMk_nhds hg)

variable [LengthComplete C]

theorem Sb.prod_iSup {ι : Sort*} (S : ι → Sb X) (T : ι → Sb Y) :
    (⨆ i, S i).prod (⨆ i, T i) = ⨆ i, (S i).prod (T i) := by
  apply eq_of_forall_ge_iff
  intro P
  simp only [prod_le, iSup_le_iff, forall_and]

namespace Score
variable (F F' : Score (Sb X)) (G G' : Score (Sb Y))

def prod : Score (Sb (bip X Y)) :=
  ofLimits (fun t => (F.ge t).prod (G.ge t))
    (fun _ _ h => Sb.prod_mono (F.ge_antitone h) (G.ge_antitone h))
    (fun t => Sb.tendsto_prod (F.tendsto_ge_left t) (G.tendsto_ge_left t))
    (by simpa using Sb.tendsto_prod F.tendsto_ge_atBot G.tendsto_ge_atBot)
    (by simpa using Sb.tendsto_prod F.tendsto_ge_atTop G.tendsto_ge_atTop)

@[simp] theorem ge_prod (t : ℝ) : (F.prod G).ge t = (F.ge t).prod (G.ge t) := rfl

@[simp] theorem gt_prod (t : ℝ) : (F.prod G).gt t = (F.gt t).prod (G.gt t) :=
  tendsto_nhds_unique ((F.prod G).tendsto_ge_right t)
    (Sb.tendsto_prod (F.tendsto_ge_right t) (G.tendsto_ge_right t))

theorem prod_sup : (F ⊔ F').prod (G ⊔ G') = F.prod G ⊔ F'.prod G' :=
  Score.ext (funext fun _ => Sb.prod_sup ..)

theorem prod_inf : (F ⊓ F').prod (G ⊓ G') = F.prod G ⊓ F'.prod G' :=
  Score.ext (funext fun _ => Sb.prod_inf ..)

@[simp] theorem prod_constant (c : ℝ) :
    (constant c : Score (Sb X)).prod (constant c : Score (Sb Y)) = constant c := by
  apply Score.ext
  funext t
  by_cases h : t ≤ c <;> simp [h]

@[simp] theorem prod_zero : (0 : Score (Sb X)).prod (0 : Score (Sb Y)) = 0 := prod_constant 0

theorem prod_map (φ : ℝ → ℝ) (h : Monotone φ) :
    (F.map φ h).prod (G.map φ h) = (F.prod G).map φ h := by
  apply ext_gt
  intro t
  simp only [gt_prod, gt_map, Sb.prod_iSup, ge_prod]

theorem prod_addConst (t : ℝ) :
    (F.addConst t).prod (G.addConst t) = (F.prod G).addConst t :=
  prod_map ..

theorem prod_add : (F + F').prod (G + G') = F.prod G + F'.prod G' := by
  apply ext_gt
  intro t
  simp only [gt_prod, gt_add, Sb.prod_iSup, ge_prod, Sb.prod_inf]

theorem prod_interval {F F' : Score (Sb X)} {G : Score (Sb Y)}
    {H : Score (Sb (bip X Y))} (h : F.prod G ≤ H) (h' : H ≤ F'.prod G) :
    ∃ F₀, prod F₀ G = H := by
  have ht : bip.fst.push (⊤ : Sb (bip X Y)) = ⊤ := by
    rw [← Sb.prod_top_top, Sb.push_fst_prod]
  refine ⟨H.push bip.fst.push bip.fst.push_mono bip.fst.continuous_push bip.fst.push_bot ht, ?_⟩
  exact Score.ext (funext fun t => Sb.prod_interval (h t) (h' t))

end Score
end OAI.NumberTheory.Langlands

