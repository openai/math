module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Null
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Support
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps
import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Find a launch giving a large advance on every nonbottom vertex.
-/

open Lab Filter

lemma level_pos {n} {v : Vtx n} (h : v ≠ ⊥) : 0 < level v := by
  obtain ⟨i,d⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i,Finset.mem_univ _, by simp [Bool.eq_true_of_not_eq_false d]⟩

lemma large (L : Lab ι) (P : Set (ι → ℝ)) (k : P.Finite) :
    ∃ z, L.Pos (qr z) ∧
      ∀ x ∈ P, ∀ n : ℕ, 0 < n → L.Pos (x + n • qr z) := by
  obtain ⟨v,g⟩ := L.exists_qpos
  have : ∀ᶠ t : ℝ in atTop, ∀ x ∈ P, L.Pos (t • qr v - -x) :=
    (eventually_all_finite k).mpr fun x _ => L.ray_eventually_above g _
  obtain ⟨n,a,b⟩ :=
    ((tendsto_natCast_atTop_atTop.eventually this).and (eventually_gt_atTop (0 : ℕ))).exists
  have eq : qr (n • v) = (n : ℝ) • qr v := by rw [map_nsmul,Nat.cast_smul_eq_nsmul]
  have h : L.Pos (qr (n • v)) := by
    rw [eq]; exact g.smul (show 0 < (n : ℝ) by positivity)
  refine ⟨n • v,h,fun x hx m w => ?_⟩
  induction m, w using Nat.le_induction with
  | base => rw [eq]; simpa [add_comm] using a x hx
  | succ m _ ih => rw [succ_nsmul,← add_assoc]; exact L.add ih h


variable (b : e.Basic)

include b

@[instance_reducible]
def lich : Entry I D →+ (ι → ℚ) :=
  AddMonoidHom.mk' e.head.lab fun _ _ => b.heading.label_add ..

lemma lab_add (c d : Entry I D) : e.head.lab (c+d) = e.head.lab c + e.head.lab d :=
  (lich b).map_add ..

variable {g : Launch M D → Prop}

lemma high (r : e.Rise g) (P : Set (ι → ℝ)) (k : P.Finite)
    {t : Stamp M} (nt : t.Normal e.st) {A} (s : RoleSpare e.st.U A)
    {Z} (thin : ThinZone e.st.U Z) :
    ∃ l : Launch M D, l.Local e ∧ g l ∧
      Away e.st A l.all ∧ e.st.Before l.all t.text ∧
      (∀ v w (k : v ≤ w), (l.board.map k).Uses e.st.U (Outside Z)) ∧
      ∀ v ≠ ⊥, ∀ x ∈ P, e.head.cone.Pos (x + qr (e.head.lab (l.bump v))) := by
  obtain ⟨z,f,h⟩ := large e.head.cone P k
  obtain ⟨l,u,a,d,hz,hg⟩ := r z f _ _ b.roles (bank_sdiff b.bank thin) A s t nt

  refine ⟨l,{u with support := fun k => (u.support k).mono (.of_forall fun _ => sdiff_le)},
    hg,a,d,fun _ _ k => (u.support k).mono (.of_forall fun _ => ?_),fun v w x hx => ?_⟩
  · rw [sdiff_eq]; exact inf_le_right
  · have : e.head.lab (l.bump v) = level v • e.head.lab l.fee := map_nsmul (lich b) _ _
    rw [this,hz,map_nsmul]
    exact h _ hx _ (level_pos w)

omit b in
lemma active {l : Launch M D} (h : l.Local e) (v) : e.st.F.supports (l.bump v).width :=
  (Apt.multiple h.width _).supports


lemma live {c : Entry I D} (s : e.st.F.supports c.width)
    (h : e.head.cone.Pos (qr (e.head.lab c))) : e.head.Live c :=
  b.heading.live_of_pos s h

theorem full_route (r : e.Rise) {t : Stamp M} (nt : t.Normal e.st) :
    (Course.full e).Route e.head t where
  toStable := (Course.basics_full True).toStable
  normal := nt
  climbs P k w x := .step (by
    intro A s Z thin
    obtain ⟨l,u,_,a,d,z,h⟩ := high b r _ (((k.image (fun c => qr (e.head.lab c))).union
      (k.image (fun c => qr (e.head.lab c) - x))).insert 0) nt s thin
    refine ⟨l,u,invited b u,a,d,z, fun c hc v hv => ⟨?_,?_⟩,fun c _ f v => ?_⟩
    · apply live b ((w c hc).add (active u v))
      rw [lab_add b,map_add]
      exact h _ hv _ (.inr (.inl ⟨c,hc,rfl⟩))
    · rw [lab_add b,map_add,add_sub_right_comm]
      exact h _ hv _ (.inr (.inr ⟨c,hc,rfl⟩))
    · rcases eq_or_ne v ⊥ with rfl|n
      · have j : l.bump ⊥ = 0 := by
          change level (⊥ : Vtx l.n) • _ = _
          simp [level]
        rwa [j,add_zero]
      exact b.heading.live_add f
        (live b (active u v) (by simpa using h v n 0 (.inl rfl)))) (.done le_rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
