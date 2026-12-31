module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.SpotStep

/-! # Propagate divided tests around the word -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {F : FieldOver R.toGround}
variable {S : Shape R} {C : Scene S F}
local notation "D" => F.osc.Frame
local notation "J" => F.osc.depth
open Shape Gauge
open Coset

lemma expand (Q : ℝ → Prop) {p a t : ℝ} (hp : 1 < p) (ha : 0 < a) (le : a ≤ t)
    (h : Q a) (step : ∀ {s s'}, a ≤ s → a ≤ s' → s' ≤ t → s' ≤ p*s → Q s → Q s') :
    Q t := by
  have iter (n : ℕ) : a ≤ min t (p^n*a) ∧ Q (min t (p^n*a)) := by
    induction n with
    | zero => simpa [min_eq_right le]
    | succ n ih =>
      have g : a ≤ p^(n+1)*a :=
        le_mul_of_one_le_left ha.le (one_le_pow₀ hp.le)
      refine ⟨le_min le g, step ih.1 (le_min le g) (min_le_left ..) ?_ ih.2⟩
      rw [mul_min_of_nonneg _ _ (zero_lt_one.trans hp).le]
      exact min_le_min (le_mul_of_one_le_left (ha.le.trans le) hp.le)
        (by rw [pow_succ',mul_assoc])
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/a) hp
  simpa only [min_eq_left ((div_lt_iff₀ ha).mp hn).le] using (iter n).2


def bite (x y : C.Framed) (i) (r : (S.profile i).SliceIdx) : D :=
  matrix (((x i).post r.1)⁻¹ * (y i).post r.1)
    ((S.profile i).step r.1).factor r.2.1 r.2.2

lemma sweep {a t : ℝ} (ha : 0 < a) (le : a ≤ t) (x y : C.Framed)
    (h : Scene.Tune.Near (.const a) (Scene.Tune.ofFramed x) (Scene.Tune.ofFramed y))
    (test : (i : R.I) → (S.profile i).SliceIdx → Prop)
    (spot : ∀ i r, Spot F (C.tag ⟨i,r.1⟩) t (bite x y i r) (test i r)) :
    C.Near (.const t) x.strings y.strings ↔ ∀ i r, test i r := by
  constructor
  · intro hy i r
    have := (hy i).post r.1
    rw [Scene.Framed.strings, Scene.Framed.strings,
      Framed.string_post, Framed.string_post] at this
    exact (spot i r).need (whole_peer F _ _ this _ _ _)
  intro yes i
  have ok : (C.tags i).DepthOK J R.p := C.depthOK F.osc i
  have xy : Framed.Box J (fun _ => a) (x i) (y i) := h.box i
  have nat : Profile.Native R.p (fun _ : (S.profile i).BoxIdx => a) :=
    .const ok.one_lt.le ha
  refine expand (fun s => String.Box J (fun _ => s) (x i).string (y i).string)
    ok.one_lt ha le (xy.string ok nat) ?_
  intro s d hs hd hdt hd' prior
  have step (j) (p : Peers F d ((x i).prev j) ((y i).prev j)) :
      Peers F d ((x i).post j) ((y i).post j) := by
    refine peer_step _ _ (C.tag ⟨i,j⟩) ((C.tags i).z_val _) _ _ _ _
      ((x i).post_eq j) ((y i).post_eq j) ?_ ha hd ?_ ?_
    · rw [Peers,mk_mul_map,mk_mul_map]
      exact p
    · cases j with
      | inl j => exact xy.latFrame ok nat _
      | inr j => exact xy.auxFrame _
    · intro q
      exact (spot i ⟨j,q⟩).enough (yes _ _) _ hdt
  constructor
  · intro j
    induction j using Fin.induction with
    | zero =>
      rw [(x i).string.start,(y i).string.start,twist]
      exact ((prior.lat _).shiftMap _ _ _ _ (ok.fw (ha.trans_le hs))).mono (ok.anti hd')
    | succ j ih => exact step (.inl j) ih
  · exact fun j => step (.inr j) (Close.refl ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
