module

public import OAI.NumberTheory.Langlands.Recording.Reveal
public import OAI.NumberTheory.Langlands.Normalized
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.NumberTheory.Langlands.IsoA.MapNorm
import OAI.NumberTheory.Langlands.Reread
import OAI.NumberTheory.Langlands.SplitDirect
import OAI.NumberTheory.Langlands.SignSplit
import OAI.NumberTheory.Langlands.Score.OverlapCost

/-!
# Displacement by revealing keys

Take all parities of signs pulled back from keys appearing along
the path. They cost at most loss times √length by CAT(0). So there's
a score within this tolerance invariant by all these signs, hence
fixed by every step. Compare via non-expansion.
-/

namespace OAI.NumberTheory.Langlands.Recording.Reveal

open scoped Ac
open bipro

variable {S H : Type}

def signs : List (Reveal S H) → Set (S → Bool)
  | [] => {fun _ => false}
  | k :: w => {f | ∃ (g : H → Bool), ∃ h, h ∈ signs w ∧ f = fun s => g (k.key s) ^^ h s}

lemma zero_mem (w : List (Reveal S H)) : (fun _ => false) ∈ signs w := by
  induction w with
  | nil => exact rfl
  | cons k w ih => exact ⟨fun _ => false, _, ih, rfl⟩

lemma key_mem (w : List (Reveal S H)) (k : Reveal S H)
    (hk : k ∈ w) (g : H → Bool) : g ∘ k.key ∈ signs w := by
  induction w with
  | nil => simp at hk
  | cons a w ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨g, _, zero_mem w, funext fun s => (Bool.xor_false _).symm⟩
    · exact ⟨fun _ => false, _, ih h, funext fun s => (Bool.false_xor _).symm⟩

lemma xor_mem (w : List (Reveal S H)) :
    ∀ g ∈ signs w, ∀ h ∈ signs w, (fun s => g s ^^ h s) ∈ signs w := by
  induction w with
  | nil => rintro _ (rfl : _ = _) _ (rfl : _ = _); rfl
  | cons k w ih =>
    rintro _ ⟨g,a,ha,rfl⟩ _ ⟨h,b,hb,rfl⟩
    refine ⟨fun j => g j ^^ h j, _, ih _ ha _ hb, funext fun s => ?_⟩
    dsimp only
    cases g (k.key s) <;> cases h (k.key s) <;> cases a s <;> cases b s <;> rfl

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D]
  [Finite S] [Finite H] {X : S → D} {F : Score (Sb (bipro X))} {d : ℝ}

lemma sign_loss (k : Reveal S H) (hk : k.Loss F d)
    (g : H → Bool) (t : ℝ) :
    (signFlip X (g ∘ k.key)).hom.Sends (F.ge (t + d)) (F.ge t) := by
  intro x hx
  let := Fintype.ofFinite H
  have eq : (signFlip X (g ∘ k.key)).hom x =
      ∑ j, if g j then -(k.mask X j) x else k.mask X j x := by
    apply el_ext
    intro s
    rw [Mor.map_sum, Finset.sum_eq_single (k.key s)]
    · cases v : g (k.key s) <;> simp [mask,v]
    · intro j _ hj
      cases g j <;> simp [mask, hj.symm]
    · simp
  rw [eq]
  exact Sb.sum_mem _ (fun j _ => by
    split
    · exact Sb.neg_mem _ (hk j t hx)
    · exact hk j t hx)

lemma sign_near (hd : 0 ≤ d) (k : Reveal S H) (hk : k.Loss F d)
    (g : H → Bool) :
    F.nd2 ((signFlip X (g ∘ k.key)).score F) ≤ d := by
  apply Score.nd2_le_of_overlap hd
  · intro t
    rw [IsoA.ge_score]
    change _ ≤ Mor.push _ _
    rw [IsoA.push_eq_pull]
    exact sign_loss k hk g t
  · intro t
    rw [IsoA.ge_score]
    exact Mor.sends_iff_push.mp (sign_loss k hk g t)

lemma signs_near (hf : F.L2) (hd : 0 ≤ d) (w : List (Reveal S H))
    (hloss : ∀ k ∈ w, k.Loss F d) :
    ∀ f ∈ signs w, F.nd2 ((signFlip X f).score F) ^ 2 ≤ d ^ 2 * w.length := by
  induction w with
  | nil =>
    rintro f (rfl : _ = _)
    have : signFlip X (fun _ => false) = .refl _ := IsoA.ext (by simp [signFlip_hom])
    simp [this]
  | cons k w ih =>
    rintro _ ⟨g,h,hh,rfl⟩
    rw [signFlip_xor X (fun s => g (k.key s)) h, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm, mul_add, mul_one]
    apply (IsoA.nd2_trans_sq hf _ _ _ _).trans
    · exact add_le_add
        (pow_le_pow_left₀ (Score.nd2_nonneg ..) (sign_near hd k (hloss k (by simp)) g) 2)
        (ih (fun a ha => hloss a (by simp [ha])) _ hh)
    · rw [← signFlip_xor, ← signFlip_xor]
      simp only [Bool.xor_comm]
    · rw [signFlip_symm]

omit [Abel D] [Measured D] [LengthComplete D] in
lemma join_signFlip (k : Reveal S H) (g : H → Bool) :
    (signFlip X (g ∘ k.key)).trans (k.joinIso X).symm =
      (k.joinIso X).symm.trans (signFlip (k.groups X) g) := by
  apply IsoA.ext
  apply ext_out
  intro s
  obtain ⟨j,hj⟩ : ∃ j, k.key s = j := ⟨_, rfl⟩
  lift s to k.fiber j using hj
  rw [IsoA.trans_hom, IsoA.trans_hom, IsoA.symm_hom, signFlip_hom,
    incl_map_seq, k.incl_join_inv, ← Mor.seq_assoc _ (k.joinIso X).inv,
    k.incl_join_inv, Mor.seq_assoc, signFlip_hom, incl_map]
  cases h : g j <;> simp [s.prop, h]

lemma step_eq (k : Reveal S H) :
    k.step F = (k.joinIso X).score (((k.joinIso X).symm.score F).reread k.order) := rfl

public lemma step_l2 (k : Reveal S H) (hf : F.L2) : (k.step F).L2 := by
  rw [step_eq, IsoA.l2_score_iff]
  exact Score.L2.reread ((IsoA.l2_score_iff ..).mpr hf) _

public lemma path_l2 (hf : F.L2) (w : List (Reveal S H)) : (path F w).L2 := by
  induction w with
  | nil => exact hf
  | cons k _ ih => exact k.step_l2 ih

variable [QLinear D]

lemma step_eq_self (k : Reveal S H)
    (h : ∀ g, (signFlip X (g ∘ k.key)).score F = F) :
    k.step F = F := by
  rw [step_eq, Score.reread, direct_of_signFlip, IsoA.score_symm_score]
  intro g
  rw [← IsoA.trans_score, ← k.join_signFlip, IsoA.trans_score, h]

omit [QLinear D] in
lemma path_near (hf : F.L2) {G : Score (Sb (bipro X))} (hg : G.L2)
    (w : List (Reveal S H)) (h : ∀ k ∈ w, k.step G = G) :
    (path F w).nd2 G ≤ F.nd2 G := by
  induction w with
  | nil => exact le_rfl
  | cons k w ih =>
    apply le_trans _ (ih (fun a ha => h a (by simp [ha])))
    calc
      _ = (k.step (path F w)).nd2 (k.step G) := by rw [path_cons, h k (by simp)]
      _ ≤ _ := by
        rw [step_eq, step_eq, IsoA.nd2_score]
        exact (Score.nd2_reread_le (by simpa using path_l2 hf w) (by simpa) _).trans
          (IsoA.nd2_score ..).le

public lemma displacement (hf : F.L2) (w : List (Reveal S H)) (d : ℝ) (hd : 0 ≤ d)
    (hloss : ∀ k ∈ w, k.Loss F d) :
    F.nd2 (path F w) ≤ 2 * d * √w.length := by
  have hn : 0 ≤ d * √w.length := mul_nonneg hd (Real.sqrt_nonneg _)
  obtain ⟨G,hg,hfg,hinv⟩ := exists_split F (signs w) hn hf (xor_mem w) fun f hf' =>
    le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact signs_near hf hd w hloss f hf') hn
  apply (Score.nd2_triangle hf hg (path_l2 hf w)).trans
  rw [Score.nd2_comm G, mul_assoc, two_mul]
  exact add_le_add hfg ((path_near hf hg w fun k hk => k.step_eq_self fun g =>
    hinv _ fun _ _ h => h _ (key_mem w k hk g)).trans hfg)

end OAI.NumberTheory.Langlands.Recording.Reveal
