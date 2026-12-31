module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Land

/-!
# Straightening in redundant frame coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Frame

open Matrix

variable [HAPI] {r n b : ℕ} [NeZero b]
variable (F : Frame r n b) {p : Axis r → Prop} {α : Type}

omit [HAPI] in
lemma via_feature {Ω α β : Type} [Sub α] (u : FinLaw Ω) (X X' : Ω → α) (Y : Ω → β)
    [Nonempty Ω] {K} (h : ∀ x y, Y x = Y y → X' x = X' y)
    (hk : u.entropy (fun x => X x - X' x) ≤ K) :
    Predicted u X Y K := by
  refine ⟨fun y => X' (Function.invFun Y y), ?_⟩
  have e (x) : X' (Function.invFun Y (Y x)) = X' x := h _ _ (Function.invFun_eq ⟨x,rfl⟩)
  simp_rw [e]
  exact hk

lemma via_pair {Ω α β γ : Type} [Sub α] [AddGroup γ] [Nonempty Ω]
    (p : FinLaw Ω) (X X' : Ω → α) (U : Ω → γ) (Y : Ω → β)
    {K} (hk : p.entropy (fun x => X x - X' x) ≤ K)
    (h : ∀ x y, Y x = Y y → X' x = X' y)
    (h' : ∀ x y, Y x = Y y → U x = U y) :
    Predicted p (fun x => (X x,U x)) Y K := by
  refine via_feature _ _ (fun x => (X' x,U x)) _
    (fun x y e => Prod.ext (h x y e) (h' x y e)) ?_
  refine le_trans ?_ hk
  apply HAPI.mono
  intro x y he
  exact Prod.ext he (show U x - U x = U y - U y from by rw [sub_self,sub_self])

attribute [local irreducible] FinLaw.entropy Predicted

lemma via_predict [Sub α] (s : Shear b p) (tag : Tier r n → α)
    {K} (f : Ext r n b → α)
    (hc : (FinLaw.unif _).entropy (fun x => tag x.1 - f x) ≤ K)
    (h : ∀ x y, F.digits s x = F.digits s y → f x = f y) :
    Straightens F.panel p tag K := by
  let u (x : Ext r n b) := project p (s.rearPerm (F.recode x.1) x.2)
  refine ⟨fun x => s.rearPerm (F.recode x),s.perm,s.triangle,?_⟩
  refine via_pair (FinLaw.unif _) (fun x => tag x.1) f u (F.digits s) hc h ?_
  · intro x y hd
    funext k i
    change s.rearPerm (F.recode x.1) x.2 k i = s.rearPerm (F.recode y.1) y.2 k i
    rw [← s.perm_fill, ← s.perm_fill]
    exact congrArg Prod.snd (congrFun (congrFun hd k) i)

variable {A : Fin r → ℝ} {i : Axis r} {K : ℝ}

lemma lo (hA : ∀ j, |A j| ≤ F.R.size 0)
    (h : Near b i (F.M *ᵥ aug A)) (hK : F.R.cost 38 ≤ K) :
    Straightens F.panel (· ≠ i) (lowTier A) K := by
  let f x j := Digit.floor n (F.loRead A j (F.predict h.lo x))
  apply F.via_predict h.lo _ f
  · apply (HAPI.pi _ (fun j x => lowTier A x.1 j - f x j)).trans
    refine le_trans ?_ hK
    apply F.R.cost_sum (by simp)
    intro j
    exact (F.close_loRead h hA (X := Prod.fst) (Y := F.predict h.lo)
      (F.close_land h.lo) j).digit_entropy
  · intro x y hd
    simp only [f,F.predict_congr h.lo hd]

lemma hi (hA : ∀ j, |A j| ≤ F.R.size 0)
    (h : Near b i ((aug A) ᵥ* F.N)) (hK : F.R.cost 38 ≤ K) :
    Straightens F.panel (· = i) (highTier A) K := by
  let f x := Digit.floor n (F.hiRead A i (F.predict h.hi x))
  apply F.via_predict h.hi _ f
  · apply (F.close_hiRead h hA (X := Prod.fst) (Y := F.predict h.hi)
      (F.close_land h.hi)).digit_entropy.trans
    exact (F.R.cost_mono (by decide)).trans hK
  · intro x y hd
    simp only [f,F.predict_congr h.hi hd]

open Real

theorem prove : FrameAPI := by
  refine ⟨fun r => ⟨((r:ℝ)+16)^38 * ((r:ℝ)+16), by positivity, ?_⟩⟩
  intro n b nz J hJ M N mn nm hM hN
  let w := J + log b + n / √b
  have hl : 0 ≤ log b := log_nonneg (by exact_mod_cast Nat.pos_of_neZero b)
  have ht : 0 ≤ (n:ℝ) / √b := by positivity
  have hw : 1 ≤ w := by unfold w; linarith only [hJ,hl,ht]

  let R : Rate r := ⟨((r:ℝ)+16)*w, le_mul_of_one_le_right (by positivity) hw⟩
  have hr : (1:ℝ) ≤ (r:ℝ)+16 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have wr : J + log b + n / √b ≤ R.J := le_mul_of_one_le_left (zero_le_one.trans hw) hr
  have hs : exp J ≤ R.size 0 := by
    rw [Rate.size,R.cost_zero]
    exact exp_le_exp.mpr (by linarith only [wr,hl,ht])
  let G : Frame r n b :=
    ⟨R, by linarith only [wr,hJ,ht], by linarith only [wr,hJ,hl],
      M,N,mn,nm,fun i j => (hM i j).trans hs, fun i j => (hN i j).trans hs⟩
  refine ⟨G.panel, fun i A hA => ?_⟩
  have hA' : ∀ j, |A j| ≤ G.R.size 0 := fun j => (hA j).trans hs
  have hK : G.R.cost 38 ≤ ((r:ℝ)+16)^38 * ((r:ℝ)+16) * w :=
    (mul_assoc _ _ w).symm.le
  exact ⟨fun h => G.lo hA' h hK,fun h => G.hi hA' h hK⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Frame
