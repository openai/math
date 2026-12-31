module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Curve

/-! Changing argument and width on curves. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Band

variable {G ι κ : Type} [AddCommGroup G] {b : Band ι G} {c : Band κ G}
variable {C : Ac} [Space C] [Abel C] {X : C} {a : Grid G X}

lemma transfer (r : κ → ι) (m : κ → K0) (p : G)
    (adr : ∀ s, b.adr (r s) = p + c.adr s)
    (pass : ∀ g, ∀ w ∈ b.code g, (fun s => m s * w (r s)) ∈ c.code (g+p))
    {f} (hf : f ∈ b.tape a) :
    (fun s => m s • f (r s)) ∈ c.tape a := by
  refine (b.weave a).routes (e := r) (g := fun s => Space.scalar _ (m s)) ?_ f hf
  intro w
  let v : c.Seed := fun g => ⟨_, by simpa using pass _ _ (w (g-p)).property⟩
  convert ((c.weave a).ok v).comp (a.shift p) using 1
  funext s
  rw [← Space.smul_eq, send, send, Grid.shift_move, adr]
  simp [Grid.move, ← Space.smul_seq, ← map_smul, v]
  congr 2
  funext g
  rw [add_sub_cancel_right]; rfl

lemma reindex (r : κ → ι) (p : G)
    (adr : ∀ s, b.adr (r s) = p + c.adr s)
    (pass : ∀ g, ∀ w ∈ b.code g, w ∘ r ∈ c.code (g+p))
    {f} (hf : f ∈ b.tape a) : (fun s => f (r s)) ∈ c.tape a := by
  simpa using transfer r (fun _ => 1) p adr (by simpa) hf

end Band


variable {L : Type} [AddCommGroup L] [Phases]

namespace Badge
variable (b : Badge L) {x : L} {d : ℤ} {u : P}

lemma q_smul (k : ℤ) (x) : b.q (k • x) = k^2 * b.q x := by
  simp only [map_zsmul, q, deg, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

lemma tw_smul (k : ℤ) (x p) : b.tw (k • x) p = k * b.tw x p := by
  simp only [map_zsmul, tw, twist, vp_smul, smul_dotProduct]
  simp

lemma path_smul (k : ℤ) (x p s) : b.path (k • x) p s = b.path x p (k*s) := by
  rw [path, path, along, along, map_zsmul, vp_smul, smul_comm s k, ← smul_assoc, zsmul_eq_mul]

lemma adr_smul (k : ℤ) (x s) : b.adr (k • x) s = b.adr x (k*s) := by
  rw [adr, adr, map_zsmul, vp_smul, smul_comm s k, ← smul_assoc, zsmul_eq_mul]

variable [Division] [TorsionData] [UnaryLaws]

lemma scroll_smul {p w} (h : w ∈ b.scroll x d u p) (k : ℤ) :
    (fun s => w (k*s)) ∈ b.scroll (k • x) (k^2*d) (k*u) p := by
  rw [mem_scroll, q_smul, tw_smul, ← mul_add, ← mul_add]
  simp_rw [path_smul]
  exact code_scale ((b.mem_scroll).mp h) k

lemma scroll_shift {p w} (h : w ∈ b.scroll x d u p) (a) :
    (fun s => w (s+a)) ∈ b.scroll x d (u+d*a) (b.path x p a) := by
  rw [mem_scroll, tw_path, add_add_add_comm, ← add_mul, ← Int.cast_add]
  simp_rw [← path_add, add_comm a]
  exact code_shift ((b.mem_scroll).mp h) a

lemma scroll_mul_code {p w} (h : w ∈ b.scroll x d u p) {e v m} (hm : m ∈ code e v) :
    m * w ∈ b.scroll x (d+e) (u+v) p := by
  rw [mem_scroll, add_comm d, add_comm u, add_assoc e, add_assoc v]
  simp_rw [Pi.mul_apply, mul_assoc]
  exact code_add_mul hm ((b.mem_scroll).mp h)

lemma scroll_div {p w} (h : w ∈ b.scroll x d u p) {a} (hz : w a = 0) :
    ∃ f ∈ b.scroll x (d-1) (u+a) p, ∀ s, w s = thetaFn (s-a) * f s := by
  obtain ⟨g, ⟨hg, hw⟩, _⟩ := code_div ((b.mem_scroll).mp h) (t := fun _ : Unit => a)
    (fun _ _ _ => rfl) (by simp [hz])
  refine ⟨fun s => g s / b.c (b.path x p s), (b.mem_scroll).mpr ?_, fun s => ?_⟩
  · simpa [sub_eq_add_neg, add_right_comm, b.ne] using hg
  · rw [← mul_div_assoc, eq_div_iff (b.ne _), hw]
    simp [mul_comm]

end Badge


variable [Division] [TorsionData] [UnaryLaws]

namespace Tile

variable {C : Ac} [Space C] [Abel C] {X : C} (t : Tile L X)
variable {x : L} {d : ℤ} {u : P} {f : P → El X}

lemma roll_scale (h : f ∈ t.roll x d u) (k : ℤ) :
    (fun s => f (k*s)) ∈ t.roll (k • x) (k^2*d) (k*u) :=
  Band.reindex _ 0 (fun _ => by rw [zero_add]; exact (t.badge.adr_smul ..).symm)
    (fun _ _ hw => by rw [add_zero]; exact t.badge.scroll_smul hw k) h

lemma roll_mul_code (h : f ∈ t.roll x d u) {e v m} (hm : m ∈ code e v) :
    (fun s => m s • f s) ∈ t.roll x (d+e) (u+v) :=
  Band.transfer id m 0 (fun _ => (zero_add _).symm)
    (fun _ _ hw => by rw [add_zero]; exact t.badge.scroll_mul_code hw hm) h

lemma roll_shift [PhaseLaws] (h : f ∈ t.roll x d u) (a) :
    (fun s => f (s+a)) ∈ t.roll x d (u+d*a) := by
  refine Band.reindex _ (t.badge.adr x a) ?_ ?_ h
  · intro s
    rw [add_comm s]
    exact t.badge.adr_add ..
  · intro r w hw
    obtain ⟨p, rfl⟩ := redV_onto r
    rw [Badge.track_at] at hw
    rw [← Badge.red_path, Badge.track_at]
    exact t.badge.scroll_shift hw a

lemma roll_div (h : f ∈ t.roll x d u) {a} (hz : f a = 0) :
    ∃ g ∈ t.roll x (d-1) (u+a), ∀ s, f s = thetaFn (s-a) • g s := by
  obtain ⟨I, _, w, y, hzero, hw⟩ := Band.expand_zero _ _ h hz
  choose v hv hv' using fun i r => t.badge.scroll_div (w i r).property (hzero i r)
  let v' (i) : (t.badge.track x (d-1) (u+a)).Seed := fun r => ⟨_, hv i r⟩
  have he (i s) : t.act (w i) s = thetaFn (s-a) • t.act (v' i) s := by
    rw [act_def, act_def, smul_move]
    simp_rw [hv']; rfl
  refine ⟨_, Tape.sum_values (s := Finset.univ) (f := fun i s => t.act (v' i) s (y i))
    (fun i _ => t.weave.ok _ _), fun s => ?_⟩
  rw [hw, Finset.smul_sum]
  simp only [← Space.smul_apply, ← he]

end Tile

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
