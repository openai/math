module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Rated.Mail
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth

/-!
# Handy cabs and vans
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands

open GaloisReciprocity Tiles Block Logic.Langlands.Pulse Real Lab

lemma log_port {A B : Alphabet} (r : Port B A) :
    log (Nat.card B) ≤ log (Nat.card A) := by
  apply log_le_log (Nat.cast_pos.mpr Nat.card_pos)
  exact_mod_cast Nat.card_le_card_of_surjective r.get (fun y =>
    ⟨_,r.get_put Classical.ofNonempty y⟩)

variable [Scope] [Clock]

lemma level_port {A B : ∀ [Tick], Alphabet} {t : ∀ [Tick], ℝ}
    (h : Moderate base (glim (t^2 * log (Nat.card A)))) (r : ∀ [Tick], Port B A) :
    Moderate base (glim (t^2 * log (Nat.card B))) := by
  apply h.of_le
  · pulse; exact mul_nonneg (sq_nonneg _) (log_nonneg (by exact_mod_cast Nat.card_pos))
  · pulse; exact mul_le_mul_of_nonneg_left (log_port r) (sq_nonneg _)

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {X : Input p} {K : ℝ} {d : ℕ}
variable {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}

variable {m : ∀ [Tick], ℕ} {c : ∀ [Tick], Cartridge X m}

namespace Rated

lemma fixed {A B : ∀ [Tick], Alphabet} (h : Rated K d c) (hb : Bench c.L s b)
    {t : ∀ [Tick], ℝ} (size : Moderate base (glim (t^2 * log (Nat.card A))))
    (r : ∀ [Tick], Port B A) :
    Handy ((c.L.slot s b).play (c.C.tag r t)) :=
  (mild_tag h.climate r (level_port size r)).handy_play h.works hb


abbrev cargo (X : Input p) (n : ℕ) := ALab.ofFinite (D p n × X.V n)

omit [Scope] [Clock] [PeriodRings] [Fact p.Prime] in
lemma vanish (n : ℕ) (x : D p n) : p^n • x = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

lemma drive (h : Rated K d c) (hb : Bench c.L s b)
    {t : ∀ [Tick], ℝ} (ht : Often (0 ≤ t))
    (size : Moderate base (glim (t^2 * log (Nat.card (X.Dial m)))))
    (B : ∀ [Tick], ALab finiteKit) (r : ∀ [Tick], X.V m → Port B.lab (X.Dial m))
    (kill : Often (∀ x : B, p^m • x = 0)) (big : Often (p^m ≤ Nat.card B))
    (read : Often (Receivable (cargo X m) B r)) :
    Handy ((c.pix s b).paint c.L.F (fun i => c.C.tag (r (c.line s b i)) t)) := by
  have f : Often (1 < Nat.card B) := by
    pulse [h.depth,big] with n g
    exact (one_lt_pow₀ (Fact.out : p.Prime).one_lt n.ne').trans_le g
  refine h.listen_marker hb (listen r s) ?_ f ht (level_port size (r 0))
  refine h.marker_ok (A := cargo X m) (B := B) hb _ ?_ kill f ?_ ?_
  · pulse
    intro x
    exact Prod.ext (vanish _ x.1) (funext fun i => vanish _ (x.2 i))
  · pulse [big] with g
    change log (Nat.card (X.Dial m)) ≤ _
    rw [X.card_dial,Nat.cast_pow _ X.q, log_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := (Fact.out : p.Prime).pos
    exact log_le_log (by positivity) (by exact_mod_cast g)
  · pulse [read] with a; exact a.reading s

section

variable (h : Rated K d c) (hb : Bench c.L s b)
    {t : ∀ [Tick], ℝ} (ht : Often (0 ≤ t))
    (size : Moderate base (glim (t^2 * log (Nat.card (X.Dial m)))))
    (r : ∀ [Tick], X.V m → X.V m) (hr : Often (r = id ∨ r = fun _ => 0))
include h hb ht size hr

lemma van :
    Handy ((c.pix s b).paint c.L.F (fun i => c.C.tag (X.van (r (c.line s b i))) t)) := by
  refine h.drive hb ht size (ALab.ofFinite (X.V m)) (fun x => X.van (r x)) ?_ ?_ ?_
  · pulse; exact fun x => funext fun i => vanish _ (x i)
  · pulse
    change _ ≤ Nat.card (X.tail m)
    rw [X.card_tail]
    have := (Fact.out : p.Prime).pos
    exact le_self_pow₀ (by exact Nat.one_le_pow m p this) X.key.hn.ne'
  · pulse [hr] with a
    rcases a with e|e
    · rw [e]; exact X.van_rec
    · rw [e]; exact X.van_rec.constant _

lemma cab :
    Handy ((c.pix s b).paint c.L.F (fun i => c.C.tag (X.cab (r (c.line s b i))) t)) := by
  refine h.drive hb ht size (ALab.ofFinite (D p m)) (fun x => X.cab (r x)) ?_ ?_ ?_
  · pulse; exact vanish _
  · pulse; exact (card_bit _ _).symm.le
  · pulse [hr] with a
    rcases a with e|e
    · rw [e]; exact X.cab_rec
    · rw [e]; exact X.cab_rec.constant _

end

end Rated
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
