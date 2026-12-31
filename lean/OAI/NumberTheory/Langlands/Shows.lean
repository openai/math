module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Entries
public import OAI.NumberTheory.Langlands.WeightMonodromy.Displays.Display
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.ScalarValue
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Acting coefficients via auxiliary profiles

To recognize an action, test at fixed stage and finite stack.
For an entry representing a coefficient this test is independent
of stage and sample, via stepping forward and enlarging. Thus the
action for the top profile restricts to all profiles.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace EN.Socket

variable {G : Geo finiteKit} (S : Socket G) [Env] [Control G] [Split G]
variable {R T : Type} [Finite R] [Finite T] [Ring R] [Ring T]

public theorem cast_multiplier (h : ℝ) (q : R →+* T) (b : R) :
    S.castAt h (AddMonoidHom.mulLeft (q b)) ≫ₐ S.castAt h q.toAddMonoidHom =
      S.castAt h q.toAddMonoidHom ≫ₐ S.castAt h (AddMonoidHom.mulLeft b) := by
  rw [← castAt_comp, ← castAt_comp]
  exact congrArg _ (AddMonoidHom.ext fun _ => (map_mul q _ _).symm)

end EN.Socket

namespace WeightMonodromy.WChip

open EN WeightMonodromy.MT Filter

variable [Env] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime] {m : Mode}
variable (O : Optic B p m)
variable {A C : Sample p 1} {l : ℕ} {s h : ℝ} {f : Image}
variable {i j : ℤ}

local notation "S" => B.geo.socket

public abbrev EndZ (B : Bank) [B.Radial] (p : ℕ) [Fact p.Prime] (l : ℕ) (h : ℝ) :=
  Mor (B.geo.socket.W.eval h (B.geo.socket.cell (Z p l)))
    (B.geo.socket.W.eval h (B.geo.socket.cell (Z p l)))

/-- Auxiliary test. -/
public abbrev Shows (h : ℝ) (f : Image) (j : ℤ) (A : Sample p 1)
    (b : Stack p l A) (v : EndZ B p l h) :=
  Displays (aux O A l h (shiftTo p j f)) (restrict B A l h)
    ((S).castAt h (AddMonoidHom.mulLeft b)) v

variable [O.Radial] (v : EndZ B p l h) {x : AinfC p}

omit [O.Radial] in
private theorem shows_transfer (q : Stack p l A →+* Stack p l C) (b : Stack p l A)
    (ha : ((S).castAt h q.toAddMonoidHom).push (aux O C l h (shiftTo p j f)) =
      aux O A l h (shiftTo p i f)) :
    Shows O h f j C (q b) v ↔ Shows O h f i A b v :=
  Displays.transfer _ ha (cast_restrict q) ((S).cast_multiplier h q b)

private theorem shows_refine (hf : Valid p s h f) (fi : On m p l i f)
    (ij : i ≤ j) (ac : A ≤ C) {b : Stack p l A} {c : Stack p l C}
    (hb : Entry x i A b) (hc : Entry x j C c) :
    Shows O h f i A b v ↔ Shows O h f j C c v := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i+n := ⟨(j-i).toNat, by omega⟩
  refine Iff.trans (shows_transfer O v _ b
    (incl_aux O ac (fi.fit A) (hf.shifted i))).symm ?_
  rw [(hb.incl ac).unique (hc.frob n)]
  refine shows_transfer O v _ c ?_
  rw [shiftTo_add, frob_aux O n (fi.fit C) (hf.shifted i)]

public theorem shows_iff (hf : Valid p s h f) (fi : On m p l i f) (fj : On m p l j f)
    {b : Stack p l A} {c : Stack p l C}
    (hb : Entry x i A b) (hc : Entry x j C c) :
    Shows O h f i A b v ↔ Shows O h f j C c v := by
  obtain ⟨D,a,d,r,hr⟩ :=
    ((eventually_ge_atTop A).and ((eventually_ge_atTop C).and
      (entry_eventually l x (max i j)))).exists
  exact (shows_refine O v hf fi (le_max_left ..) a hb hr).trans
    (shows_refine O v hf fj (le_max_right ..) d hc hr).symm

public theorem read_flat (fit : On m p l j (flat p s h)) (A : Sample p 1) :
    (restrict B A l h).push (aux O A l h (shiftTo p j (flat p s h))) = ⊤ := by
  rw [read_zval O (valid_flat ..) fit, zval_flat]

private theorem exists_zact (s : ℝ) (l : ℕ) (h : ℝ) (x : AinfC p) :
    ∃ v : EndZ B p l h, ∀ ⦃j : ℤ⦄ ⦃A : Sample p 1⦄ ⦃b : Stack p l A⦄,
      On m p l j (flat p s h) → Entry x j A b → Shows O h (flat p s h) j A b v := by
  have hf := valid_flat p s h
  obtain ⟨i,fi⟩ := (hf.ready m l).exists
  obtain ⟨A,b,hb⟩ := (entry_eventually l x i).exists
  obtain ⟨v,hv⟩ := Displays.exists_display ((S).castAt h (AddMonoidHom.mulLeft b))
    (monic_restrict_aux O A fi (hf.shifted i)) (read_flat O fi A)
  exact ⟨v, fun _ _ _ fj hc => (shows_iff O v hf fi fj hb hc).mp hv⟩

public section

/-- Scalar action at this width. -/
def zact (s : ℝ) (l : ℕ) (h : ℝ) (x : AinfC p) : EndZ B p l h :=
  (exists_zact O s l h x).choose

variable {b : Stack p l A}

theorem shows_flat (fit : On m p l j (flat p s h)) (hb : Entry x j A b) :
    Shows O h (flat p s h) j A b (zact O s l h x) :=
  (exists_zact O s l h x).choose_spec fit hb

theorem zact_eq (fit : On m p l j (flat p s h)) (hb : Entry x j A b)
    (hv : Shows O h (flat p s h) j A b v) : zact O s l h x = v :=
  Displays.unique (shows_flat O fit hb) hv (read_flat O fit A)

theorem shows_zact (hf : Valid p s h f) (fi : On m p l i f) (hb : Entry x i A b) :
    Shows O h f i A b (zact O s l h x) := by
  have hg := valid_flat p s h
  obtain ⟨j,fj,gj⟩ := ((hf.ready m l).and (hg.ready m l)).exists
  obtain ⟨C,c,hc⟩ := (entry_eventually l x j).exists
  exact (shows_iff O _ hf fi fj hb hc).mpr
    (Displays.mono (shows_flat O gj hc) (aux_mono O (fj.fit C) (gj.fit C)
      (hg.shifted j) (slide_mono _ hf.le_flat)))

theorem push_zact (hf : Valid p s h f) (fit : On m p l j f) (hb : Entry x j A b) :
    (zact O s l h x).push (zval O l h f) =
      (restrict B A l h).push
        (((S).castAt h (AddMonoidHom.mulLeft b)).push (aux O A l h (shiftTo p j f))) := by
  rw [← read_zval O hf fit A]
  exact Displays.push (shows_zact O hf fit hb)

theorem stable_zact (l : ℕ) (hf : Valid p s h f) (x : AinfC p) :
    (zact O s l h x).push (zval O l h f) ≤ zval O l h f := by
  obtain ⟨j,hj⟩ := (hf.ready m l).exists
  obtain ⟨A,b,hb⟩ := (entry_eventually l x j).exists
  rw [push_zact O hf hj hb, ← read_zval O hf hj A]
  exact Mor.push_mono _ (stable_aux O (hj.fit A) (hf.shifted j) _)

variable (s l h)

theorem zact_zero : zact O s l h 0 = 0 := by
  obtain ⟨j,hj⟩ := ((valid_flat p s h).ready m l).exists
  apply zact_eq O _ hj (Entry.zero j (seed p) l)
  rw [Shows, show AddMonoidHom.mulLeft (0 : Stack p l (seed p)) = 0 from
    AddMonoidHom.ext fun _ => zero_mul _, Socket.castAt, map_zero, AF.map_zero]
  exact Displays.zero _ _

theorem zact_one : zact O s l h 1 = aid _ := by
  obtain ⟨j,hj⟩ := ((valid_flat p s h).ready m l).exists
  apply zact_eq O _ hj (Entry.one j (seed p) l)
  rw [Shows, show AddMonoidHom.mulLeft (1 : Stack p l (seed p)) = .id _ from
    AddMonoidHom.ext fun _ => one_mul _, Socket.castAt_id]
  exact Displays.aid _ _

theorem zact_add (x y) : zact O s l h (x+y) = zact O s l h x + zact O s l h y := by
  obtain ⟨j,hj⟩ := ((valid_flat p s h).ready m l).exists
  obtain ⟨A,⟨b,hb⟩,c,hc⟩ := ((entry_eventually l x j).and (entry_eventually l y j)).exists
  apply zact_eq O _ hj (hb.add hc)
  rw [Shows, show AddMonoidHom.mulLeft (b+c) = .mulLeft b + .mulLeft c from
    AddMonoidHom.ext fun _ => add_mul _ _ _, Socket.castAt, map_add, AF.map_add]
  exact Displays.add (shows_flat O hj hb) (shows_flat O hj hc)

theorem zact_mul (x y) : zact O s l h (x*y) = zact O s l h y ≫ₐ zact O s l h x := by
  have hf := valid_flat p s h
  obtain ⟨j,hj⟩ := (hf.ready m l).exists
  obtain ⟨A,⟨b,hb⟩,c,hc⟩ := ((entry_eventually l x j).and (entry_eventually l y j)).exists
  apply zact_eq O _ hj (hb.mul hc)
  rw [mul_comm b c, Shows, show AddMonoidHom.mulLeft (c*b) = (AddMonoidHom.mulLeft c).comp (.mulLeft b) from
    AddMonoidHom.ext fun _ => mul_assoc _ _ _, Socket.castAt_comp]
  exact Displays.seq (shows_flat O hj hc) (shows_flat O hj hb)
    (stable_aux O (hj.fit A) (hf.shifted j) c)

end
end WeightMonodromy.WChip
end OAI.NumberTheory.Langlands
