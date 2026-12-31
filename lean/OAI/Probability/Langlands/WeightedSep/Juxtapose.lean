module

public import OAI.Probability.Langlands.WeightedSep.Costs

/-!
# Juxtaposing two panels and two matrices
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Score bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K H : Type} [Finite I] [Finite J] [Finite K] [Finite H]

def Part (I J : Type) (b : Bool) := bif b then J else I

instance (b : Bool) : Finite (Part I J b) := by
  cases b <;> simp only [Part, Bool.cond_false, Bool.cond_true] <;> infer_instance

def row (F : Panel I E) (G : Panel J E) : ∀ b, Panel (Part I J b) E :=
  Bool.rec F G

variable (e : K ≃ I ⊕ J)

def tags : K ≃ Σ b, Part I J b := e.trans (Equiv.sumEquivSigmaBool ..)

/-- Juxtapose. -/
def beside (F : Panel I E) (G : Panel J E) : Panel K E :=
  pack (row F G) (tags e)

variable (F : Panel I E) (G : Panel J E)

theorem mem_beside (t : ℝ) (x : K → El E) :
    tuple x ∈ (beside e F G).ge t ↔
      tuple (fun i => x (e.symm (.inl i))) ∈ F.ge t ∧
      tuple (fun j => x (e.symm (.inr j))) ∈ G.ge t := by
  rw [beside, ge_pack, Sb.mem_pack, Bool.forall_bool]
  rfl

theorem view_beside (m) :
    view m (beside e F G) = beside e (view m F) (view m G) := by
  have h : (fun i => view m (row F G i)) = row (view m F) (view m G) :=
    funext (by rintro (_|_) <;> rfl)
  unfold beside pack
  rw [view_map, view_direct, h]

theorem beside_zero : beside e 0 0 = (0 : Panel K E) := by
  have h : row (E := E) (I := I) (J := J) 0 0 = fun _ => 0 :=
    funext (by rintro (_|_) <;> rfl)
  rw [beside, pack, h, direct_zero, RankHom.mapScore_zero]

def blockRow (f : MatIso I I) (g : MatIso J J) :
    ∀ b, MatIso (Part I J b) (Part I J b) := Bool.rec f g

def block (f : MatIso I I) (g : MatIso J J) : MatIso K K :=
  (MatIso.blocks (blockRow f g)).pull (tags e) (tags e)

theorem block_act [QLinear C] (f : MatIso I I) (g : MatIso J J) :
    (block e f g).act (beside e F G) = beside e (f.act F) (g.act G) := by
  unfold block beside
  rw [MatIso.blocks_act_pack]
  exact congrArg (pack · _) (funext (by rintro (_|_) <;> rfl))

variable {F G} {F' : Panel I E} {G' : Panel J E}

theorem range_beside {a b : ℝ} (hf : F.InRange a b) (hg : G.InRange a b) :
    (beside e F G).InRange a b := by
  unfold beside pack
  refine InRange.mapScore _ ((inRange_direct _).mpr ?_)
  rintro (_|_)
  · exact hf
  · exact hg

private theorem row_l2 (hf : F.L2) (hg : G.L2) : ∀ i, (row F G i).L2 :=
  Bool.rec hf hg

theorem l2_beside (hf : F.L2) (hg : G.L2) : (beside e F G).L2 := by
  unfold beside pack
  exact L2.mapScore _ ((l2_direct _).mpr (row_l2 hf hg))


/-- Weighted mean of costs, without division by the individual widths
(they can vanish). -/
theorem beside_eq [Nonempty K] (he : 0 < len C E)
    (hf : F.L2) (hg : G.L2) (hf' : F'.L2) (hg' : G'.L2) :
    Nat.card K * (beside e F G).nd2 (beside e F' G') ^ 2 =
      Nat.card I * F.nd2 F' ^ 2 + Nat.card J * G.nd2 G' ^ 2 := by
  unfold beside pack
  rw [RankHom.nd2_mapScore _ (by simp), nd2_direct_sq (row_l2 hf hg) (row_l2 hf' hg'),
    Fintype.sum_bool, Length.apply_bipro (ι := Bool), Fintype.sum_bool, add_comm]
  simp only [copies.len_eq]
  have hc : (Nat.card (Part I J true) : ℝ) * len C E + Nat.card (Part I J false) * len C E =
      Nat.card K * len C E := by
    rw [Nat.card_congr e, Nat.card_sum, Nat.cast_add, add_mul, add_comm]
    rfl
  rw [hc, mul_div_mul_right _ _ he.ne', mul_div_mul_right _ _ he.ne', mul_add,
    ← mul_assoc, ← mul_assoc (Nat.card K : ℝ)]
  have hk := Nat.cast_ne_zero (R := ℝ) |>.mpr (Nat.card_pos (α := K)).ne'
  rw [mul_div_cancel₀ _ hk, mul_div_cancel₀ _ hk]
  rfl

theorem block_eq [Nonempty K] [QLinear C] (he : 0 < len C E)
    (hf : F.L2) (hg : G.L2) (f : MatIso I I) (g : MatIso J J) :
    Nat.card K * (beside e F G).moved2 (block e f g) ^ 2 =
      Nat.card I * F.moved2 f ^ 2 + Nat.card J * G.moved2 g ^ 2 := by
  unfold moved2
  rw [block_act, beside_eq e he hf hg (hf.act f) (hg.act g)]

def rows (H : Type) : H × K ≃ H × I ⊕ H × J :=
  ((Equiv.refl H).prodCongr e).trans (Equiv.prodSumDistrib ..)

def cols (H : Type) : K × H ≃ I × H ⊕ J × H :=
  (e.prodCongr (Equiv.refl H)).trans (Equiv.sumProdDistrib ..)

theorem beside_rep (F : Panel I E) (G : Panel J E) :
    (beside e F G).replicate H = beside (rows e H) (F.replicate H) (G.replicate H) := by
  apply ext_array
  simp only [ge_replicate, Sb.mem_replicate, mem_beside, forall_and]
  exact fun _ _ => Iff.rfl

theorem rep_beside (X : Panel H E) :
    X.replicate K = beside (cols e H) (X.replicate I) (X.replicate J) := by
  apply ext_array
  intro t x
  simp only [ge_replicate, Sb.mem_replicate, mem_beside]
  rw [e.symm.surjective.forall, Sum.forall]
  rfl

/-- Exchange cost between two panels (one-panel special case = switch²). -/
def exchange (F : Panel I E) (X : Panel H E) :=
  (F.replicate H).nd2 (X.tile (Equiv.prodComm H I)) ^ 2

theorem exchange_comm (F : Panel I E) (X : Panel H E) : exchange F X = exchange X F := by
  unfold exchange replicate
  rw [← nd2_reindex _ _ (Equiv.prodComm H I), reindex_tile, reindex_tile, nd2_comm]
  rfl

theorem exchange_le [Nonempty K] [Nonempty H] (he : 0 < len C E)
    (hf : F.L2) (hg : G.L2) {X : Panel H E} (hx : X.L2) :
    Nat.card I * exchange F X ≤ Nat.card K * exchange (beside e F G) X := by
  have w : X.tile (Equiv.prodComm H K) = beside (rows e H)
      (X.tile (Equiv.prodComm H I)) (X.tile (Equiv.prodComm H J)) := by
    apply ext_array
    intro t x
    simp only [ge_tile, Sb.mem_tile, mem_beside]
    rw [e.symm.surjective.forall, Sum.forall]
    rfl
  have hp : (0 : ℝ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  apply le_of_mul_le_mul_left _ hp
  unfold exchange
  rw [← mul_assoc, ← mul_assoc (Nat.card H : ℝ), ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.card_prod, ← Nat.card_prod, beside_rep, w,
    beside_eq _ he (hf.replicate _) (hg.replicate _) (hx.tile _) (hx.tile _)]
  exact le_add_of_nonneg_right (by positivity)

theorem switch_le [Nonempty K] [Nonempty I] (he : 0 < len C E)
    (hf : F.L2) (hg : G.L2) :
    ((Nat.card I : ℝ) / Nat.card K)^2 * F.switch ^ 2 ≤ (beside e F G).switch ^ 2 := by
  have h₁ := exchange_le e he hf hg hf
  rw [exchange_comm (beside ..)] at h₁
  have h₂ := exchange_le e he hf hg (l2_beside e hf hg)
  have hp : (0 : ℝ) < Nat.card K := Nat.cast_pos.mpr Nat.card_pos
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  change _ * exchange F F ≤ exchange (beside ..) _ * _
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (Nat.card I)),
    mul_le_mul_of_nonneg_left h₂ hp.le]

theorem exchange_rep [Nonempty J] (F : Panel I E) (X : Panel H E) :
    exchange (F.replicate J) X = exchange F X := by
  let d : H × J × I ≃ J × H × I := {
    toFun := fun (a,b,c) => (b,a,c)
    invFun := fun (a,b,c) => (b,a,c)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have h : ((F.replicate J).replicate H) = (F.replicate H).tile d := by
    apply ext_array
    intro t x
    simp only [ge_replicate, ge_tile, Sb.mem_tile, Sb.mem_replicate]
    rw [forall_comm]
    rfl
  have h' : X.tile (Equiv.prodComm H (J × I)) = (X.tile (Equiv.prodComm H I)).tile d := by
    rw [tile_tile]
    rfl
  unfold exchange
  rw [h, h', nd2_tile]

theorem switch_rep [Nonempty J] (F : Panel I E) :
    (F.replicate J).switch ^ 2 = F.switch ^ 2 := by
  change exchange (F.replicate J) _ = exchange F F
  rw [exchange_rep, exchange_comm, exchange_rep]

end OAI.Probability.Langlands.WeightedSep
