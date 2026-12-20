module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Bars
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-!
# Lifting compatible maps of window systems to tower morphisms

See `Frame.liftHom` (general), `Lat.liftHom` (windows),
`Tower.liftHom` (bars).
-/

@[expose] public section
noncomputable section

open Filter
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj
namespace Tower

variable {H : Stage} {M : H.Motion} {T S : Tower M}
variable {a b c d : ℝ}

theorem Lat.Pane.q_eq {L K : T.Lat} (P : L.Pane K) (x y) :
    P.q x = P.q y ↔ x.val - y.val ∈ K := by
  rw [← sub_eq_zero, ← map_sub, P.ker]
  rfl

namespace Frame
variable (F : T.Frame)

theorem ev_le (L : T.Lat) : ∀ᶠ a in atBot, L ≤ F.lat a := by
  simpa only [down, zero_add] using L.ev_le_down (F.lat 0)

theorem ev_small (L : T.Lat) : ∀ᶠ a in atTop, F.lat a ≤ L := by
  simpa only [down, zero_add] using (F.lat 0).ev_down_le L

theorem ev_mem (x : T) : ∀ᶠ a in atBot, x ∈ F.lat a := by
  simpa only [down, zero_add] using (F.lat 0).ev_mem_down x

theorem sep {x : T} (h : ∀ a, x ∈ F.lat a) : x = 0 :=
  (F.lat 0).sep_down (fun a ↦ by rw [down]; exact h _)

theorem ext_of_mem {x y : T} (hx : x ∈ F.lat a) (hy : y ∈ F.lat a)
    (h : ∀ b, (F.pane a b).q ⟨x, hx⟩ = (F.pane a b).q ⟨y, hy⟩) :
    x = y :=
  sub_eq_zero.mp (F.sep fun b ↦ ((F.pane a b).q_eq ..).mp (h b))

theorem reconstruct (z : ∀ b, (F.pane a b).obj)
    (h : ∀ {b d} (hb : d ≤ b), F.trim le_rfl hb (z b) = z d) :
    ∃ x, ∀ b, (F.pane a b).q x = z b := by
  choose x hx using fun b ↦ (F.pane a b).surj (z b)
  have eq {b d} (hb : d ≤ b) : (x b).val - (x d).val ∈ F.lat d := by
    apply ((F.pane a d).q_eq (x b) (x d)).mp
    rw [hx d, ← h hb, ← hx b, trim_q]
  obtain ⟨s, hs⟩ := (F.ev_small (T.tail 0)).exists
  let t (n : ℕ) := s+n
  have mt : Monotone t := fun _ _ h ↦ by dsimp [t]; gcongr
  obtain ⟨y, hy⟩ := Lat.complete_of_small (F.anti.comp_monotone mt)
    (fun n ↦ by simpa [down, Lat.tail_down, t] using Lat.down_mono (n : ℝ) hs)
    (fun n ↦ (x (t n)).val)
    (fun n ↦ eq (mt n.le_succ))
  have close (b) : y - (x b).val ∈ F.lat b := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b - s)
    have bn : b ≤ t n := by dsimp [t]; linarith
    simpa using (F.lat b).add_mem (F.anti bn (hy n)) (eq bn)
  have ya : y ∈ F.lat a := by
    simpa using (F.lat a).add_mem (close a) (x a).property
  refine ⟨⟨y, ya⟩, fun b ↦ ?_⟩
  rw [← hx b, Lat.Pane.q_eq]
  exact close b

theorem safe_of_panes (G : S.Frame) (f : T → S)
    (h : ∀ a b, ∃ g : (F.pane a b).obj ⟶ₒ (G.pane a b).obj, ∀ x,
      ∃ hx, g ((F.pane a b).q x) = (G.pane a b).q ⟨f x.val, hx⟩) :
    Safe T S f := by
  intro i
  obtain ⟨a, ha⟩ := (F.ev_le (T.tail i)).exists
  filter_upwards [(G.lat a).upper_ev] with j hj l
  obtain ⟨b, hb⟩ := (G.ev_small (S.tail l)).exists
  filter_upwards [(F.lat b).lower_ev] with k hk
  obtain ⟨u, hu⟩ := (T.tailPane i k).map_ex (F.pane a b) T.id ha hk
  obtain ⟨v, hv⟩ := (G.pane a b).map_ex (S.tailPane j l) S.id hj hb
  obtain ⟨g, hg⟩ := h a b
  refine ⟨v.comp (g.comp u), fun x ↦ ?_⟩
  obtain ⟨hx, e⟩ := hg ⟨T.id x.val, ha x.property⟩
  refine ⟨hj hx, ?_⟩
  change v (g (u ((T.tailPane i k).q x))) = _
  erw [hu, e, hv]
  rfl

theorem liftHom (G : S.Frame)
    (g : ∀ a b, (F.pane a b).obj ⟶ₒ (G.pane a b).obj)
    (comm : ∀ (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x),
      g c d (F.shift s ha hb x) = G.shift s ha hb (g a b x)) :
    ∃ f : T ⟶ₜ S, ∃ h : ∀ a, f.Sends (F.lat a) (G.lat a), ∀ a b x,
      g a b ((F.pane a b).q x) = (G.pane a b).q ⟨_, h a x.property⟩ := by
  have trim {a b c d} (ha : c ≤ a) (hb : d ≤ b) (x) :
      g c d (F.trim ha hb x) = G.trim ha hb (g a b x) := by
    change g c d (F.bars.trim ha hb x) = G.bars.trim ha hb _
    rw [Bars.trim_eq, G.bars.trim_eq]
    exact comm 0 _ _ x
  choose p hp using fun a x ↦ G.reconstruct (fun b ↦ g a b ((F.pane a b).q x))
    (by intro b d hb; rw [← trim, trim_q])
  have eq {a c} (h : c ≤ a) (x : (F.lat a).sg) :
      (p a x).val = (p c ⟨_, F.anti h x.property⟩).val := by
    apply G.ext_of_mem (G.anti h (p a x).property) (p c _).property
    intro b
    change _ = (G.pane c b).q (p c _)
    rw [← G.trim_q h le_rfl (p a x), hp, hp, ← trim, trim_q]
  choose depth hd using fun x ↦ (F.ev_mem x).exists
  let f (x : T) := (p (depth x) ⟨x, hd x⟩).val
  have rep (a) (x : (F.lat a).sg) : f x.val = (p a x).val := by
    rcases le_total a (depth x.val) with h | h
    · exact eq h _
    · exact (eq h x).symm
  have sends (a) {x} (hx : x ∈ F.lat a) : f x ∈ G.lat a := by
    have e : f x = _ := rep a ⟨x, hx⟩
    rw [e]
    exact (p a _).property
  have sq (a b) (x) :
      g a b ((F.pane a b).q x) = (G.pane a b).q ⟨_, sends a x.property⟩ := by
    rw [← hp]
    exact congrArg _ (Subtype.ext (rep a x).symm)
  have add (x y) : f (x+y) = f x + f y := by
    obtain ⟨a, hx, hy⟩ := ((F.ev_mem x).and (F.ev_mem y)).exists
    apply G.ext_of_mem (sends a ((F.lat a).add_mem hx hy))
      ((G.lat a).add_mem (sends a hx) (sends a hy))
    intro b
    refine (sq a b (⟨x, hx⟩ + ⟨y, hy⟩)).symm.trans ?_
    rw [map_add, map_add, sq, sq, ← map_add]
    rfl
  have zero : f 0 = 0 := by simpa using add 0 0
  have roll (s x) : f (T.roll s x) = S.roll s (f x) := by
    obtain ⟨a, hx⟩ := (F.ev_mem x).exists
    apply G.ext_of_mem (sends _ (F.roll_mem s hx)) (G.roll_mem s (sends _ hx))
    intro d
    have ha := le_refl (a + s)
    have hb := le_of_eq (sub_add_cancel d s).symm
    rw [← sq _ _ ⟨_, F.roll_mem s hx⟩, ← F.shift_q s ha hb ⟨_, hx⟩, comm, sq, shift_q]
  have safe := F.safe_of_panes G f (fun a b ↦ ⟨g a b, fun x ↦ ⟨_, sq a b x⟩⟩)
  exact ⟨⟨⟨⟨f, zero⟩, add⟩, roll, safe⟩, fun a _ hx ↦ sends a hx, sq⟩

end Frame

/-- Compatible maps between systems of bars induce a tower map. -/
theorem liftHom (T S : Tower M) (g : ∀ a b, T.bar a b ⟶ₒ S.bar a b)
    (comm : ∀ (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x),
      g c d (T.bars.shift s ha hb x) = S.bars.shift s ha hb (g a b x)) :
    ∃ f : T ⟶ₜ S, ∃ h : ∀ a, f.Sends (T.tail a) (S.tail a), ∀ a b x,
      g a b (T.see a b x) = S.see a b ⟨_, h a x.property⟩ :=
  T.frame.liftHom S.frame g comm

namespace Lat

/-- Compatible maps on translated windows induce a tower map. -/
theorem liftHom (L : T.Lat) (K : S.Lat)
    (g : ∀ a b, (L.down a).window (L.down b) ⟶ₒ (K.down a).window (K.down b))
    (comm : ∀ (s) {a b c d} (ha : c ≤ a+s) (hb : d ≤ b+s) (x),
      g c d (shiftWin s (L.down_down_le ha) (L.down_down_le hb) x) =
        shiftWin s (K.down_down_le ha) (K.down_down_le hb) (g a b x)) :
    ∃ f : T ⟶ₜ S, ∃ h : f.Sends L K, ∀ a b,
      f.win (h.down a) (h.down b) = g a b := by
  obtain ⟨f, hf, sq⟩ := L.frame.liftHom K.frame g comm
  change ∀ a, f.Sends (L.down a) (K.down a) at hf
  have h : f.Sends L K := by simpa using hf 0
  refine ⟨f, h, fun a b ↦ Obj.Hom.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (L.down a).cls_surj (L.down b) z
  rw [Hom.win_cls]
  exact (sq a b x).symm

end OAI.NumberTheory.ShaFiniteness.Tower.Lat
