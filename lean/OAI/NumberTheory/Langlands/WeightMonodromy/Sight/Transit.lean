module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Spoke
public import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.Win.RawFlow.Parcel
import OAI.NumberTheory.Langlands.Panel.PanelRuleBasic

/-!
# Carrying a cell and its mail through subrows and quotients

Uses generic mono/epi and AR strictness (automatic in neutral systems).
Also controls the flow itself: the square for the passive inclusion of rows
is exact, for projection is one-sided (ample for slot estimates).

No assumption on scale (length rate) of the rows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open scoped Ac

variable {Ω Ξ I : Type} {n : I → ℝ} {R S : AR n}
  {v : I} {x y : R.C}

section

variable {C : Ac} [Abel C] {X Y : C} {f : Mor X Y} {g : Mor X X} {g' : Mor Y Y}

private theorem pull_range (h : f.Monic) (hs : g ≫ₐ f = f ≫ₐ g')
    (hid : g' ≫ₐ g' = g') :
    f.pull g'.range = g.range := by
  apply le_antisymm
  · rintro z ⟨y, hy⟩
    refine ⟨z, h ?_⟩
    rw [← Mor.seq_apply, hs, Mor.seq_apply, ← hy, ← Mor.seq_apply, hid]
  · rintro _ ⟨z, rfl⟩
    refine ⟨f z, ?_⟩
    rw [← Mor.seq_apply, ← hs, Mor.seq_apply]

private theorem pull_iso (hg : g.Epic) (hg' : g'.Monic)
    (hs : g ≫ₐ f = f ≫ₐ g') (U : Sb Y) :
    f.pull (g'.push U) = g.push (f.pull U) := by
  rw [← hg.push_pull (f.pull _), ← Mor.seq_pull, hs, Mor.seq_pull, hg'.pull_push]

end

variable {P : AR.Passive (Ω × Ξ) R S} {d : S.Stationary}
  {T : GradeSys.{0}} {M : Signals Ω T}
  {L : Panel.Law (Ω × Ξ)} (hp : P.Valid L)

include hp

private theorem lamp_idem {ι : Type} [Fintype ι]
    (p : Page Ω ι) (z : ι → ℝ) (t a b : ℝ) :
    spoke P v x (lamp Ξ p z t) a b ≫ₐ spoke P v x (lamp Ξ p z t) a b =
      spoke P v x (lamp Ξ p z t) a b := by
  have h : (P.rowOp (lamp Ξ p z t)).app x ≫ₐ (P.rowOp (lamp Ξ p z t)).app x =
      (P.rowOp (lamp Ξ p z t)).app x := hp.row_alg (.idem ..) x
  rw [spoke, ← Mor.seg_seq, ← AF.map_seq, h]

private theorem knob_iso (e : Equiv.Perm Ω) (a b : ℝ) :
    (spoke P v x (knob Ξ e) a b).IsIso :=
  let g := e.prodCongr (Equiv.refl Ξ)
  (S.winAt v a b).map_isIso (f := (P.rowOp (.gate g)).app x)
    ⟨(P.rowOp (.gate g⁻¹)).app x,
      hp.row_alg.gate_seq (mul_inv_cancel g) x,
      hp.row_alg.gate_seq (inv_mul_cancel g) x⟩

open ArithmeticGeometry.Langlands.Adic

variable {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {G : Type}
  {r : Slate G Key} {s : Shot r.q} {B : Bank T Key}

section Pull

variable {f : Mor y x} (hs : R.Strict f) (hf : (R.gen.map f).Monic)

include hs hf

theorem along_monic (a b) : ((along P v f).seg a b).Monic :=
  monic_along hp (hs.monic hf v a b)

variable (C : Cell P d v x M)

omit hf in
theorem Cell.range_free (w : PosReal) :
    C.page.Free (w := w) ((along P v f).seg 0 w).range := by
  rw [range_along hp]
  change C.page.Free (w := w) (P.winSub v ((R.winAt v 0 w).map f).range)
  rw [← hs.sp_range]
  exact C.mixed _ w

theorem Cell.push_free (w : PosReal) (u : Sb (R.gen y)) :
    C.page.Free (w := w) (((along P v f).seg 0 w).push (P.winSub v (R.sp v u 0 w))) := by
  rw [push_along hp]
  change C.page.Free (w := w) (P.winSub v (((R.winAt v 0 w).map f).push _))
  rw [← hs.sp_push (by rw [hf.ker]; exact bot_le)]
  exact C.mixed _ w

def Cell.pull [Win.RoomAPI] : Cell P d v y M where
  page := C.page.pull (S.win_law v _).toExact (S.win_law v _) (along P v f)
    (sync d v _) (along_monic hp hs hf) (C.range_free hp hs)
  mixed u w := C.page.pull_free _ _ _ _ _ _ _ (C.push_free hp hs hf w u)
  slice := by
    intro ι _ p z t w U h
    change Mor.pull _ (C.page.map _ _) = _
    rw [C.slice p z t h]
    exact pull_range (along_monic hp hs hf ..) (along_spoke ..) (lamp_idem hp ..)
  gate w u e := by
    change Mor.pull _ (C.page.map _ _) = Mor.push _ (Mor.pull _ (C.page.map _ _))
    rw [C.gate]
    exact pull_iso (knob_iso hp ..).epic (knob_iso hp ..).monic (along_spoke ..) _

def down (F : CellFlow P v x r s) : CellFlow P v y r s :=
  F.pull (S.win_law v _).toExact (S.win_law v _) (along P v f) (along_monic hp hs hf)

variable {C}
theorem Cell.Mail.down [Win.RoomAPI] {F} (h : C.Mail B r s F) :
    (C.pull hp hs hf).Mail B r s (Sight.down hp hs hf F) :=
  fun k hk t ht a =>
    F.match_pull _ _ _ (S.win_law v _) (S.win_law v _) (h k hk t ht a)
      _ _ (C.pull hp hs hf).page (fun _ _ => rfl)

/-- Pushforward of the restricted flow agrees. -/
theorem down_push (F : CellFlow P v x r s) (u) :
    ((along P v f).seg _ _).push ((down hp hs hf F).map u) =
      F.map (fun i => ((along P v f).seg _ _).push (u i)) :=
  F.push_pull (S.win_law v _).toExact (S.win_law v _) (along P v f)
    (along_monic hp hs hf) u

end Pull

section Push

variable {f : Mor x y} (hs : R.Strict f) (hf : (R.gen.map f).Epic)

include hs hf

theorem along_epic (a b) : ((along P v f).seg a b).Epic :=
  epic_along hp (hs.epic hf v a b)

variable (C : Cell P d v x M)

omit hf in
theorem Cell.ker_free (w : PosReal) :
    C.page.Free (w := w) ((along P v f).seg 0 w).ker := by
  rw [ker_along hp]
  change C.page.Free (w := w) (P.winSub v ((R.winAt v 0 w).map f).ker)
  rw [← hs.sp_ker]
  exact C.mixed _ w

theorem Cell.pull_free (w : PosReal) (u : Sb (R.gen y)) :
    C.page.Free (w := w) (((along P v f).seg 0 w).pull (P.winSub v (R.sp v u 0 w))) := by
  rw [pull_along hp]
  change C.page.Free (w := w) (P.winSub v (((R.winAt v 0 w).map f).pull _))
  rw [← hs.sp_pull (by rw [hf.range]; exact le_top)]
  exact C.mixed _ w

def Cell.push [Win.RoomAPI] : Cell P d v y M where
  page := C.page.push (S.win_law v _) (along P v f)
    (sync d v _) (along_epic hp hs hf) (C.ker_free hp hs)
  mixed u w := C.page.push_free _ _ _ _ _ _ (C.pull_free hp hs hf w u)
  slice := by
    intro ι _ p z t w U h
    change Mor.push _ (C.page.map _ _) = _
    rw [C.slice p z t h, ← Mor.push_top, ← Mor.seq_push, along_spoke, Mor.seq_push,
      Mor.push_top, (along_epic hp hs hf _ _).range, Mor.push_top]
  gate w u e := by
    change Mor.push _ (C.page.map _ _) = Mor.push _ (Mor.push _ (C.page.map _ _))
    rw [C.gate, ← Mor.seq_push, along_spoke, Mor.seq_push]

def condense (F : CellFlow P v x r s) : CellFlow P v y r s :=
  F.push (S.win_law v _) (S.win_law v _) (along P v f) (along_epic hp hs hf)

variable {C}
theorem Cell.Mail.condense [Win.RoomAPI] {F} (h : C.Mail B r s F) :
    (C.push hp hs hf).Mail B r s (Sight.condense hp hs hf F) :=
  fun k hk t ht a =>
    F.match_push _ _ _ (S.win_law v _) (S.win_law v _) (h k hk t ht a)
      _ _ (C.push hp hs hf).page (fun _ _ => rfl)

/-- Projecting window cuts does not increase transfer error. -/
theorem toll_condense (F : CellFlow P v x r s)
    (U : s.B → Win.Raw (R.win v x) r.w) (V : Win.Raw (R.win v x) r.v) :
    toll (condense hp hs hf F)
      (fun i => (((R.win v).map f).seg 0 r.w).push (U i))
      ((((R.win v).map f).seg 0 r.v).push V) ≤ toll F U V := by
  simp only [toll, leftRaw, ← push_along hp]
  exact F.gap_push (S.win_law v _) (S.win_law v _) (along P v f) (along_epic hp hs hf) _ _

end Push

omit hp

theorem toll_mono (F : CellFlow P v x r s)
    {U U' : s.B → Win.Raw (R.win v x) r.w} {V V' : Win.Raw (R.win v x) r.v}
    (h : U' ≤ U) (h' : V ≤ V') :
    toll F U V ≤ toll F U' V' :=
  (gap_mono_left (P.winSub_mono h') _).trans
    (gap_anti_right (F.mono (fun i => P.winSub_mono (h i))) _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
