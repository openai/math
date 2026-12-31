module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Transit
public import OAI.NumberTheory.Langlands.Rack.Ark.Through
public import OAI.NumberTheory.Langlands.AR.Room

/-!
# Reverse toll (debit)

Cost of containing the transferred cut in the target cut.
'Clear' point transfer in a room of a left row: after any dimming,
flowing the clips can cost some debit, but at most the average negative
call at dimmed sources (scaled by ratio of widths).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic

variable {I Ω Ξ : Type} {n : I → ℝ} {R S : AR n} {P : AR.Passive (Ω × Ξ) R S}
    {i : I} {x : R.C} {p : ℕ} [Fact p.Prime]
    {G : Type} {Key : Drift p → Type*} {r : Slate G Key} {s : Shot r.q}
    (F : CellFlow P i x r s)

def debit (u : s.B → Win.Raw (R.win i x) r.w) (v : Win.Raw (R.win i x) r.v) : ℝ :=
  gap (F.map (fun j => leftRaw P i x (u j))) (leftRaw P i x v)

lemma gap_push_monic {C : Ac} [Abel C] [Measured C] {X Y : C}
    {f : Mor X Y} (hf : f.Monic) (u v) : gap (f.push u) (f.push v) = gap u v := by
  rw [f.gap_gc, hf.pull_push]

lemma debit_down {L : Panel.Law (Ω × Ξ)} (hp : P.Valid L)
    {y : R.C} {f : Mor y x} (hs : R.Strict f) (hf : (R.gen.map f).Monic) (u v) :
    debit (down hp hs hf F) u v =
      debit F (fun j => (((R.win i).map f).seg _ _).push (u j))
        ((((R.win i).map f).seg _ _).push v) := by
  rw [debit, ← gap_push_monic (along_monic (v := i) hp hs hf _ _), down_push]
  simp only [leftRaw, push_along hp, debit]

variable {e : R.Stationary} {Q : R.Room e i x}

def Clears (a : s.B → Q) (b : Q) : Prop :=
  ∀ {Z : Type} [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z] [BTMetric Z] [CompleteSpace Z]
    {z : Z} (d : BT.Dimmer (0 : Q) z),
    debit F
      (fun j => (Q.win r.w).symm (Rack.Ark.vend d r.w (a j)))
      ((Q.win r.v).symm (Rack.Ark.vend d r.v b)) ≤
    r.v / r.w * s.B.avg (fun j => gap z (d.restrict (a j)))

variable {e' : S.Stationary}
    {Q' : S.Room e' i (P.row x)}
    {k : Q → Q'}

theorem clears_of_ark (hk : Rack.LeftEmb k) (h0 : k 0 = 0)
    (hl : ∀ (w : PosReal) (u : Win.Raw (R.win i x) w),
      Q'.lift (leftRaw P i x u) = k (Q.lift u))
    {η : ℝ} (T : Rack.Ark Q' s.B η) (h : r.v.val = η * r.w)
    (a : s.B → Q) (b : Q) (ht : T.map (fun j => k (a j)) 0 = k b) :
    Clears (P := P) (i := i) (x := x) (r := r) (s := s)
      (Q'.flow (T.flow 0 h)) a b := by
  intro Z _ _ _ _ _ _ z d
  apply T.gap_raw hk h0 h d a b ht
  · intro j; rw [hl, ← Q.val_win, OrderIso.apply_symm_apply]
  · rw [hl, ← Q.val_win, OrderIso.apply_symm_apply]

variable {F}

theorem Clears.down {L : Panel.Law (Ω × Ξ)} (hp : P.Valid L)
    {y : R.C} {f : Mor y x} (hs : R.Strict f) (hf : (R.gen.map f).Monic)
    {Z : R.Room e i y} (d : BT.Dimmer (0 : Q) (0 : Z))
    (hd : ∀ w (u : Win.Raw (R.win i y) w), d.emb w (Z.win w u) =
      Q.win w ((((R.win i).map f).seg _ _).push u))
    {a : s.B → Q} {b : Q} (hc : Clears F a b) :
    debit (down hp hs hf F) (fun j => Z.cut _ _ (d.restrict (a j))) (Z.cut _ _ (d.restrict b))
      ≤ r.v / r.w * s.B.avg (fun j => gap 0 (d.restrict (a j))) := by
  have H (w : PosReal) (t : Q) :
      (((R.win i).map f).seg 0 w).push (Z.cut _ _ (d.restrict t)) =
      (Q.win w).symm (Rack.Ark.vend d w t) := by
    apply (Q.win w).injective
    rw [← hd, Z.win_cut, OrderIso.apply_symm_apply]
    rfl
  rw [debit_down]
  simp_rw [H]
  exact hc d

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
