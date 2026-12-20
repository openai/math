module
public import OAI.NumberTheory.RankCircuits.LT.Match.Disjoint
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

/-! Single-spot components and cyclic folding at split spots. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {r : Row}

structure Beam (w : Spot E r) (g x : GL2 (Ade E)) : Prop where
  root : Rooted {w.place} x
  here : GL2.map w.place.read x = GL2.map w.place.read g

variable {w : Spot E r}

lemma Beam.unique {g x y} (hx : Beam w g x) (hy : Beam w g y) : x = y := by
  apply Rooted.ext
  intro u
  by_cases e : u = w.place
  · subst u; exact hx.here.trans hy.here.symm
  · rw [hx.root u e, hy.root u e]

variable {t : Flight F E}
local notation "spin" => GL2.map (Ade.map t.job)
local notation "raise" => GL2.map (Ade.map t.i)
local notation "shift" => Spot.under t.job (r:=r)

lemma spin_raise (g) : spin (raise g) = raise g := by
  apply GL2.ext <;> exact t.jobA_i _

lemma from_place {w u : Spot E r} (e : w.place = u.place) : w = u := by cases e; rfl

lemma shift_inj : Function.Injective shift := by
  apply Function.LeftInverse.injective (g:=shift^[t.d.pred])
  intro u
  rw [← Function.iterate_succ_apply, Nat.succ_pred_eq_of_pos t.prime.pos, t.under_job_d]

variable {g : GL2 (Ade F)} {x}

lemma Beam.turn (hx : Beam (shift w) (raise g) x) : Beam w (raise g) (spin x) where
  root := by
    refine (hx.root.map _).mono ?_
    rintro ⟨s,u⟩ e
    change (u.under t.job).place = (shift w).place at e
    have : s = r := congrArg Place.row e
    subst s
    have : shift u = shift w := from_place e
    rw [shift_inj this]; exact rfl
  here := by
    rw [view_map (w:=w) t.job rfl, hx.here, ← view_map, spin_raise]

lemma Beam.iter (hx : Beam w (raise g) x) (u : Spot E r) (j : ℕ) :
    GL2.map u.place.read (spin^[j] x) =
      if shift^[j] u = w then GL2.map u.place.read (raise g) else 1 := by
  induction j generalizing u with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply]
    split
    · subst u; exact hx.here
    · exact hx.root _ (fun e => by cases e; contradiction)
  | succ j ih =>
    rw [Function.iterate_succ_apply', view_map (w:=u) t.job rfl, ih,
        Function.iterate_succ_apply]
    split
    · rw [← view_map, spin_raise]
    · rw [map_one]

private lemma only {G H : Type*} [Group G] [Group H] (p : G →* H) (σ : G → G)
    {i n : ℕ} (hi : i < n) {x : G} (h : ∀ j < n, j ≠ i → p (σ^[j] x) = 1) :
    p (bfold σ n x) = p (σ^[i] x) := by
  have k (m : ℕ) (hm : m ≤ n) :
      p (bfold σ m x) = if i < m then p (σ^[i] x) else 1 := by
    induction m with
    | zero => simp [bfold_zero]
    | succ m ih =>
      rw [bfold_succ, map_mul, ih (by omega)]
      by_cases e : m = i
      · subst m; simp
      · rw [h m hm e, mul_one]
        split_ifs <;> first | rfl | omega
  rw [k n le_rfl, ite_eq_left hi]

lemma Beam.fold {v : Spot F r} (hx : Beam w (raise g) x) (hw : w.under t.i = v)
    (hg : Rooted {v.place} g) (hs : t.Split v) :
    bfold spin t.d x = raise g := by
  have local_x : Rooted (Place.under t.i ⁻¹' {v.place}) x :=
    hx.root.mono (Set.singleton_subset_iff.mpr (congrArg Spot.place hw))
  apply Rooted.ext
  rintro ⟨s,u⟩
  by_cases hu : (u.under t.i).place = v.place
  · have : s = r := congrArg Place.row hu
    subst s
    change GL2.map u.place.read _ = _
    obtain ⟨i,hi,e⟩ := t.under_trans ((from_place hu).trans hw.symm)
    rw [only _ _ hi, hx.iter, ← t.under_deck, ite_eq_left e]
    intro j hj hj'
    rw [hx.iter, ← t.under_deck, ite_eq_right]
    exact fun h => hj' (t.split_inj (from_place hu) hs
      (Finset.mem_range.mpr hj) (Finset.mem_range.mpr hi) (h.trans e.symm))
  · rw [local_x.flight_fold _ _ hu, hg.map _ _ hu]

lemma rotate (t : Flight F E) (A B : Amp (GL2 (Ade E))) :
    (A*B).push t.castUp =
      (B * A.push (GL2.map (Ade.map t.job))).push t.castUp := by
  apply Amp.ext
  intro f hf
  rw [push_apply _ t.continuous_castUp hf, push_apply _ t.continuous_castUp hf,
      mul_apply _ _ (by fun_prop), mul_apply _ _ (by fun_prop),
      swap A B (by fun_prop)]
  refine congrArg _ (funext fun y => ?_)
  rw [push_apply _ (by fun_prop) (by fun_prop)]
  exact congrArg _ (funext fun x => congrArg f (t.castUp_mul x y))

lemma slide (X : Spot E r → Amp (GL2 (Ade E))) (H)
    (h : ∀ u, (X (shift u)).push spin = X u)
    (hc : ∀ u, Commute (X u) H)
    (w w' : Spot E r) (e : w.under t.i = w'.under t.i) :
    (X w * H).push t.castUp = (X w' * H).push t.castUp := by
  obtain ⟨j,-,k⟩ := t.under_trans e
  rw [← k, t.under_deck]
  clear k
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih, Function.iterate_succ_apply']
    symm
    rw [rotate, h, ← (hc _).eq]

lemma align {τ : Type*} (X : τ → Spot E r → Amp (GL2 (Ade E)))
    (h : ∀ i u, (X i (shift u)).push spin = X i u)
    (hc : ∀ i u j v, Commute (X i u) (X j v))
    (s z : τ → Spot E r) (e : ∀ i, (s i).under t.i = (z i).under t.i)
    (l : List τ) :
    (l.map (fun i => X i (s i))).prod.push t.castUp =
      (l.map (fun i => X i (z i))).prod.push t.castUp := by
  suffices aux : ∀ H, (∀ i u, Commute (X i u) H) →
      ((l.map (fun i => X i (s i))).prod * H).push t.castUp =
      ((l.map (fun i => X i (z i))).prod * H).push t.castUp by
    simpa only [mul_one] using aux 1 fun _ _ => .one_right _
  induction l with
  | nil => simp
  | cons i l ih =>
    have c (a : τ → Spot E r) (u) :
        Commute (X i u) (l.map (fun j => X j (a j))).prod :=
      .list_prod_right _ _ (by simpa using fun _ _ => hc _ _ _ _)
    intro H hH
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_assoc,
        slide _ _ (h i) (fun u => (c s u).mul_right (hH i u)) _ _ (e i),
        ← mul_assoc, (c s _).eq, (c z _).eq, mul_assoc, mul_assoc]
    exact ih _ fun _ _ => (hc _ _ _ _).mul_right (hH _ _)

end OAI.NumberTheory.RankCircuits.LT.Match
