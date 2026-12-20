module

public import OAI.NumberTheory.RankCircuits.Aero.Playbill
public import OAI.NumberTheory.RankCircuits.Aero.Quote

/-! # A ticket per mesh stage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


open PF
variable [Finite α] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}


/-- Peak at state. -/
def play (σ : K →+* L) (M : Mesh) (n : ℕ) (x : Config S K α) (i : State S v na k) :=
  peak (plain i.price) σ M n i.t x

/-- Machine average. -/
def ticket (m : Mean (Rep S v na k)) (σ : K →+* L) (M : Mesh) (n : ℕ) (x : Config S K α) :=
  rate m (play σ M n x)


open Truss
variable [NumberField K] [Nonempty α] (m : Mean (Rep S v na k)) {σ : K →+* L}
  (hσ : Mode σ v na k) (M : Mesh) (hn : 0 < n) {x : Config S K α}


include hσ in
lemma ticket_menu {T : Truss K α} (p : T.Pos S) (hp : (showAt p).Valid) :
    ticket m σ M n (showAt p) = m.avg ((menu M hn p hp).eval σ) :=
  ((menu_quote m hσ _).congr
    (fun i => play_peak M hn p hp σ i (plain i.price) (fun _ _ => rfl))).rate


include hσ hn in
lemma play_quote (hx : x.Valid) : Quote m (play σ M n x) (ticket m σ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu m hσ M hn p hx]
  exact (menu_quote m hσ _).congr fun i =>
    play_peak M hn p hx σ i (plain i.price) (fun _ _ => rfl)


include hn in
lemma Inner.peak_quote (d : Inner K L) (m : Mean (d.Rep S)) (hx : x.Valid) :
    Quote m (fun i => peak (d.market i) d.σ M n i.t x) (ticket m d.σ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu m d.mode M hn p hx]
  exact (menu_quote m d.mode _).congr fun i =>
    play_peak M hn p hx d.σ i (d.market i) (fun _ _ => rfl)

section

include hσ hn

lemma ticket_nn (hx : x.Valid) : 0 ≤ ticket m σ M n x :=
  (quote_const ..).le (play_quote m hσ M hn hx) (fun _ => peak_nn hn hx.sep)

lemma ticket_mono (hx : x.Valid) {y : Config S K α} (hy : y.Good) :
    ticket m σ M n x ≤ ticket m σ M n (x+y) :=
  (play_quote m hσ M hn hx).le (play_quote m hσ M hn (hx.add hy))
    (fun _ => peak_mono hn hx.sep _)

lemma ticket_free (hx : x.Valid) {p : S.Site} {f : α → β} (h : x.Holds p f) :
    ticket m σ M n (x + record p f) = ticket m σ M n x :=
  (play_quote m hσ M hn hx.record).eq (play_quote m hσ M hn hx)
    (fun _ => peak_free hn hx.sep h)


lemma ticket_move {p q : S.Site} {d : ℝ} (h : Scene.Step p q d)
    {f : α → β} (hx : (x + record p f).Valid) :
    ticket m σ M n (x + record q f) ≤ ticket m σ M n (x + record p f) + d * rangeLog f :=
  (play_quote m hσ M hn ((valid_move_record q).mp hx)).le
    ((play_quote m hσ M hn hx).add ((step_quote m h).mul_const _)) (fun _ => peak_move hn hx.sep)


variable [Finite β] [Nonempty β]

lemma ticket_pull (hx : x.Valid) (e : β ≃ α) :
    ticket m σ M n (pull e x) = ticket m σ M n x :=
  (play_quote m hσ M hn (hx.pull e.injective)).eq (play_quote m hσ M hn hx) (fun _ => peak_pull x e)

lemma ticket_prod (hx : x.Valid) {y : Config S K β} (hy : y.Valid) :
    ticket m σ M n (x.prod y) = ticket m σ M n x + ticket m σ M n y :=
  (play_quote m hσ M hn (hx.prod hy)).eq
    ((play_quote m hσ M hn hx).add (play_quote m hσ M hn hy)) (fun _ => peak_prod hn hx hy)

end

variable (F : Formula S K)

include hn

lemma ticket_fin (hx : x.Valid) (v : FinPlace K) :
    ticket (F.hot v) v.2 M n x ≤ ticket F.cold F.σ₀ M n x := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu _ (.fin v.2 1 zero_lt_one) M hn p hx,
      ticket_menu _ (.cold F.σ₀) M hn p hx]
  exact F.fin _ v


lemma ticket_arch (hx : x.Valid) (σ : Arch K) :
    ticket (F.warm σ) σ M n x ≤ ticket F.cold F.σ₀ M n x + M.fees.total x := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu _ (.arch σ 1 zero_lt_one) M hn p hx,
      ticket_menu _ (.cold F.σ₀) M hn p hx]
  refine (F.arch (menu M hn p hx) σ).trans ?_
  exact (menu_quote _ (.cold F.σ₀) _).le
    ((menu_quote _ (.cold F.σ₀) _).add (quote_const ..)) (fun _ => play_pay_le ..)


lemma ticket_scale (hx : x.Valid) {r : ℝ} (hr : 0 < r) :
    ticket F.cold F.σ₀ M n (Config.scale r x) = r * ticket F.cold F.σ₀ M n x := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  have hp' : (showAt (magnify p r)).Valid := by rw [show_magnify]; exact hx.scale hr.le
  rw [← show_magnify, ticket_menu _ (.cold F.σ₀) M hn _ hp', ticket_menu _ (.cold F.σ₀) M hn p hx]
  calc
    _ = r * F.toMeans.c ((menu M hn p hx).scale r hr) :=
        (menu_quote _ (.cold F.σ₀) _).eq ((menu_quote _ (.cold F.σ₀) _).const_mul r)
          (fun _ => play_scale ..)
    _ = _ := congrArg (r * ·) (F.scale ..)


lemma ticket_pf (hx : x.Valid) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (ticket F.cold F.σ₀ M n x - ticket (F.hot v) v.2 M n x) ≤
      ∑ σ, (ticket (F.warm σ) σ M n x - ticket F.cold F.σ₀ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  simp_rw [ticket_menu F.cold (.cold F.σ₀) M hn p hx,
    fun v => ticket_menu (F.hot v) (.fin v.2 1 zero_lt_one) M hn p hx,
    fun σ => ticket_menu (F.warm σ) (.arch σ 1 zero_lt_one) M hn p hx]
  exact F.pf _ s
