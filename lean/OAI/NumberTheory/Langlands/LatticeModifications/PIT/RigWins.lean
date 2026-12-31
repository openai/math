module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hoisting
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Squeeze pays off a rig

State induction. Use joint detection or generation on the appropriate
battery for one move. Charge costs there telescope except for the
observed tests and span errors. A rank-one battery does not rescale debt.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {d : Tonnage I}
local infixl:65 " ⋒ " => moreCargo

namespace TrimRig

variable {t : TrimRig M} {C Z : I → Tokens} {x y w : Qty} {P Q R S : Plate p}

namespace Ready

variable (r : t.Ready s p d C x y)
    (k : s.Adjusted) (l : ∀ i, (p i).Full)
    (n : SeaNow s C w Z)

include r k l n

theorem detect {j : ℕ} {v} {Y : Fin j → I → Tokens}
    (yok : SeaBulk s (C ⋒ Z) v Y)
    (g : JointRaise s (x+w) (y+w) P Q R S Y)
    (ih : ∀ h, t.Wins s d (Z ⋒ Y h) R S) :
    t.Wins s d Z P Q := by
  obtain ⟨E,f,rk,pay,joint⟩ := g
  have c := Tonnage.Zero.sum fun h =>
    ((r.left.ordPay n k r.spare l (yok.load h) (pay h) rfl).add (ih h)).add
      (r.kernel (n.add (yok.load h)))
  have e := (r.slack n).add (c.add (r.right.joint n k r.spare l yok joint))
  refine e.down (fun _ => Spat.debt_nonneg ..) ?_
  have squares := eventually_all.mpr fun h => r.step n (yok.load h) (f h)
  filter_upwards [squares,rk] with i z rank
  have m := Spat.detect (t.a.wr E i P Z) (t.b.wr E i Q Z)
    (fun h => t.a.wr E i R (Z ⋒ Y h)) (fun h => t.b.wr E i S (Z ⋒ Y h)) z
  simpa only [RigSkiff.wr,moreCargo, Spat.lash_debt _ (l i).toGood, Spat.lash_slack _ (l i).toGood,
    Spat.lash_kernel _ (l i).toGood, rank, mul_one] using! m

omit k l in
private theorem square_final {j} {v} {Y : Fin (j+1) → I → Tokens}
    (yok : SeaBulk s (C ⋒ Z) v Y) {E} (h) (f : StepOp (Y h) E) :
    ∀ᶠ i in s.U.f,
      Spat.Square ((t.link i ((Z ⋒ partialAt Y h) i)).lash (E i))
        ((t.link i ((Z ⋒ full Y) i)).lash (E i)) (p i)
        (t.a.up i p f (Z ⋒ partialAt Y h) (Z ⋒ full Y))
        (t.b.up i p f (Z ⋒ partialAt Y h) (Z ⋒ full Y)) := by
  rw [← moreCargo_full Y h, ← moreCargo_assoc]
  refine r.step (u := v) (n.add (yok.piece h)) ?_ f
  change SeaNow s (C ⋒ (Z ⋒ partialAt Y h)) _ _
  rw [← moreCargo_assoc]
  exact yok.final (Finset.notMem_erase _ _)

theorem generate {j : ℕ} {v} {Y : Fin (j+1) → I → Tokens}
    (yok : SeaBulk s (C ⋒ Z) v Y)
    {E} {f : ∀ h, StepOp (Y h) E} (rk : RankOne M s.U E)
    (g : Generate s (x+w) P R f)
    (pay : ∀ h, OrdPay s (y+w+j • v) Q S (f h))
    (ih : ∀ h, t.Wins s d (Z ⋒ partialAt Y h) P Q) :
    t.Wins s d (Z ⋒ full Y) R S := by
  have last (h) : SeaNow s (C ⋒ (Z ⋒ partialAt Y h)) v (Y h) := by
    rw [← moreCargo_assoc]
    exact yok.final (Finset.notMem_erase _ _)
  rw [add_assoc] at pay
  have c := Tonnage.Zero.sum fun h =>
    Tonnage.Zero.add (ih h) (r.right.ordPay (Z' := Z ⋒ full Y)
      (n.add (yok.piece h)) k r.spare l (last h) (pay h)
      (by rw [moreCargo_assoc,moreCargo_full]))
  have e := (r.left.generate n k r.spare l yok g).add c
  refine e.down (fun _ => Spat.debt_nonneg ..) ?_
  have squares := eventually_all.mpr fun h => r.square_final n yok h (f h)
  filter_upwards [squares,rk] with i z rank
  have m := Spat.generate (t.a.wr E i R (Z ⋒ full Y)) (t.b.wr E i S (Z ⋒ full Y))
    (fun h => t.a.wr E i P (Z ⋒ partialAt Y h))
    (fun h => t.b.wr E i Q (Z ⋒ partialAt Y h)) z
  simpa only [RigSkiff.wr, Spat.lash_debt _ (l i).toGood, rank, mul_one] using! m

theorem win_limit (R S : ℝ → Plate p)
    (a : ∀ δ > 0, OrdLEUpTo s (x+w) P (R δ) δ)
    (b : ∀ δ > 0, OrdLEUpTo s (y+w) (S δ) Q δ)
    (ih : ∀ δ > 0, t.Wins s d Z (R δ) (S δ)) :
    t.Wins s d Z P Q := by
  obtain ⟨L,f,ca⟩ := r.left.room
  obtain ⟨N,g,cb⟩ := r.right.room
  refine Tonnage.Zero.of_eps (fun _ => Spat.debt_nonneg ..) fun ε hε => ?_
  let δ := ε / (L + 1 + N)
  have u := add_pos (add_pos f zero_lt_one) g
  have e : 0 < δ := div_pos hε u
  filter_upwards [ca,cb, r.left.charge_bound n k r.spare l (a δ e),
    r.right.charge_bound n k r.spare l (b δ e), Tonnage.Zero.eps (ih δ e) e]
    with i ca cb a b v
  refine (Spat.shift ..).trans ((add_le_add (add_le_add
    (a.trans (mul_le_mul_of_nonneg_left ca e.le)) v)
    (b.trans (mul_le_mul_of_nonneg_left cb e.le))).trans ?_)
  have D : δ * (L + 1 + N) = ε := div_mul_cancel₀ _ u.ne'
  rw [← D, mul_add, mul_add, mul_one, add_mul, add_mul, ← mul_assoc, ← mul_assoc δ N]

end Ready

private theorem scalar_square (g : Scalars p) (i) (Z : Tokens) :
    Spat.Square (t.link i Z) (t.link i Z) (p i) ((g i).app _) ((g i).app _) :=
  ⟨_, ((g i).natural _).symm, ((g i).natural _).symm⟩

private def Success (t : TrimRig M) (s : Station I) (d : Tonnage I)
    (C : I → Tokens) (x y u v : Qty) (P Q : Plate p) :=
  ∀ {Z w}, SeaNow s C w Z → x+w = u → y+w = v → t.Wins s d Z P Q

private theorem success (r : t.Ready s p d C x y)
    (k : s.Adjusted) (l : ∀ i, (p i).Full) {u v}
    (h : Squeeze s u v P Q) : t.Success s d C x y u v P Q := by
  induction h with
  | top =>
    rintro Z w n rfl rfl
    refine (r.slack n).down (fun _ => Spat.debt_nonneg ..) (.of_forall fun i => ?_)
    unfold tab
    rw [show t.b.value i (p := p) ⊤ (Z i) = ⊤ from (t.b.box i _).top (l i)]
    exact Spat.top ..
  | bot =>
    rintro Z w n rfl rfl
    refine Tonnage.Zero.of_eps (fun _ => Spat.debt_nonneg ..)
      (fun ε e => .of_forall fun i => ?_)
    refine le_trans (b := 0) ?_ (mul_pos e (d.pos i)).le
    unfold tab
    rw [show t.a.value i (p := p) ⊥ (Z i) = ⊥ from (t.a.box i _).bot (l i)]
    exact (Spat.bot ..).le
  | mono a _ b ih =>
    rintro Z w n rfl rfl
    exact (((r.left.charge n k r.spare l a).add (ih n rfl rfl)).add
      (r.right.charge n k r.spare l b)).down (fun _ => Spat.debt_nonneg ..)
        (.of_forall fun _ => Spat.shift ..)
  | @sup _ _ A _ B _ _ ih ih' =>
    rintro Z w n rfl rfl
    refine (Tonnage.Zero.add (ih n rfl rfl) (ih' n rfl rfl)).down
      (fun _ => Spat.debt_nonneg ..) (.of_forall fun i => ?_)
    unfold tab
    rw [show t.a.value i (A ⊔ B) (Z i) =
      t.a.value i A (Z i) ⊔ t.a.value i B (Z i) from Chest.sup _ (l i) ..]
    exact Spat.join ..
  | @inf _ _ _ A B _ _ ih ih' =>
    rintro Z w n rfl rfl
    refine ((r.slack n).add ((Tonnage.Zero.add (ih n rfl rfl) (r.kernel n)).add
      (Tonnage.Zero.add (ih' n rfl rfl) (r.kernel n)))).down (fun _ => Spat.debt_nonneg ..)
      (.of_forall fun i => ?_)
    unfold tab
    rw [show t.b.value i (A ⊓ B) (Z i) =
      t.b.value i A (Z i) ⊓ t.b.value i B (Z i) from Chest.inf _ (l i) ..]
    exact Spat.cap ..
  | limit A B a b _ ih =>
    rintro Z w n rfl rfl
    exact r.win_limit k l n A B a b (fun _ e => ih _ e n rfl rfl)
  | push c h _ ih =>
    rintro Z w n rfl rfl
    refine Tonnage.Zero.down (ih n rfl rfl) (fun _ => Spat.debt_nonneg ..) ?_
    filter_upwards [h] with i hi
    have eq (a : RigSkiff M) (P) :
        a.value i (Plate.push P c) (Z i) = ((c i).app _).push (a.value i P (Z i)) :=
      ((Chest.compatible (a.box i _) hi).push (l i) _).symm
    unfold tab
    rw [eq,eq]
    exact Spat.forward _ _ (scalar_square ..)
  | pull c h _ ih =>
    rintro Z w n rfl rfl
    refine ((r.slack n).add (Tonnage.Zero.add (ih n rfl rfl) (r.kernel n))).down
      (fun _ => Spat.debt_nonneg ..) ?_
    filter_upwards [h] with i hi
    have eq (a : RigSkiff M) (P) :
        a.value i (Plate.pull P c) (Z i) = ((c i).app _).pull (a.value i P (Z i)) :=
      ((Chest.compatible (a.box i _) hi).pull (l i) _).symm
    unfold tab
    rw [eq,eq]
    exact Spat.backward _ _ (scalar_square ..)
  | raisePack j h f _ ih =>
    rintro Z w n rfl rfl
    obtain ⟨Y,a,q⟩ := SeaBulk.fin k h (r.spare.union n.spare) j
    exact r.detect k l n a (f Y ⟨q,a.disj⟩) (fun i =>
      ih (n.add (a.load i)) (add_assoc ..).symm (add_assoc ..).symm)
  | peelPack j m h f _ ih =>
    rintro Z w n rfl rfl
    obtain ⟨Y,a,q⟩ := SeaBulk.family k h (r.spare.union n.spare)
      (Fin j × Fin (m+1))
    have row (i) := a.sub (fun u => (i,u)) (fun _ _ e => congrArg Prod.snd e)
    obtain ⟨det,b⟩ := f (fun i j => Y (i,j))
      (fun i => ⟨fun _ => q _, (row i).disj⟩) a.union.disj
    refine r.detect k l n a.union det (fun i => ?_)
    obtain ⟨E,f,v,g,pay⟩ := b i
    exact r.generate k l n (row i) v g pay (fun h =>
      ih (n.add ((row i).piece h)) (add_assoc ..).symm (add_assoc ..).symm)

theorem Ready.wins (r : t.Ready s p d C x y)
    (k : s.Adjusted) (l : ∀ i, (p i).Full)
    (h : Squeeze s x y P Q) :
    t.Wins s d (fun _ => ∅) P Q :=
  success r k l h (.empty ..) (add_zero _) (add_zero _)

end TrimRig

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
