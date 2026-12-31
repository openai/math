module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Rates

/-!
# Per-token premium allowances

Charge the float only on wick dust.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme

open Supply Finset Filter

def spot (t : Token) : Bool :=
  match t.kind with
  | .dust .. => t.wick
  | _ => false

def levy (d : Draft) (T : Tray) (ε : ℝ) (t : Token) : ℝ :=
  (if spot t then scale d - 1 else 0) + share T.kit.tokens (ε/2)

/-- Control of the total premium. -/
structure Frugal (d : Draft) (T : Tray) (ε : ℝ) : Prop where
  pos : 0 < ε
  low : scale d - 1 ≤ ε
  room : scale d - 1 ≤ 2 * float d.n
  total {A : Tokens} : A ⊆ T.kit.tokens → ∑ t ∈ A, levy d T ε t ≤ ε

variable {d : Draft} {T : Tray} {ε : ℝ} {S : Scheme} {t : Token}

lemma share_le_levy : share T.kit.tokens (ε/2) ≤ levy d T ε t :=
  le_add_of_nonneg_left (by split; exact sub_nonneg.mpr (one_scale d).le; exact le_rfl)

lemma Frugal.pos_levy (f : Frugal d T ε) : 0 < levy d T ε t :=
  (share_pos (half_pos f.pos) _).trans_le share_le_levy

lemma Frugal.lit (f : Frugal d T ε) {F} (k : t.kind = .dust F) (l : S.lights t) :
    scale d - 1 ≤ levy d T ε t := by
  simpa [levy,spot,k,l.2] using
    le_add_of_nonneg_right (a := scale d - 1) (share_pos (half_pos f.pos) T.kit.tokens).le

private lemma frugal (p : 0 < ε)
    {F : Face}
    (tickets : ∀ t ∈ T, t.shape = F ∧ t.draft.n = d.n ∧ t.name ≤ d.n)
    (few : F.slots.card ≤ d.n)
    (room : scale d - 1 ≤ 2 * float d.n)
    (small : (Wick.ceiling d.n : ℝ) * (2 * float d.n) ≤ ε / 2) :
    Frugal d T ε where
  pos := p
  room := room
  low := by
    have k : (1 : ℝ) ≤ Wick.ceiling d.n := by
      exact_mod_cast Nat.succ_le_iff.mpr
        (show 0 < Wick.ceiling d.n by unfold Wick.ceiling; positivity)
    exact room.trans ((le_mul_of_one_le_left
      (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr (float_pos _).le)) k).trans
        (small.trans (half_le_self p.le)))
  total {A} a := by
    simp only [levy,sum_add_distrib]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have h := Wick.count tickets (few.trans (Nat.le_succ _))
      ((filter_subset (fun t => spot t) _).trans a) (fun t m => by
        have s := (mem_filter.mp m).2
        cases e : t.kind <;> simp [spot,e] at s
        exact ⟨s,_,rfl⟩)
    exact (add_le_add ((mul_le_mul (Nat.cast_le.mpr h) room
      (sub_nonneg.mpr (one_scale _).le) (by positivity)).trans small)
        (sum_share (half_pos p) a)).trans_eq (add_halves ε)

namespace Choir

open scoped Topology

variable {I : Type} {U : UFrame I} {D : Deck U} {τ : Tempo U} (v : S.Choir D τ)
include v

lemma ae_frugal (p : 0 < ε) :
    ∀ᶠ i in U.f, Frugal (τ.design.seq i) (D.tray i) ε := by
  have lim := v.valid_tempo.design.tendsto
  have rate : Tendsto (fun n => (Wick.ceiling n : ℝ) * (2 * float n)) atTop (𝓝 0) := by
    have eq (n) : (Wick.ceiling n : ℝ) * (2 * float n) =
        2 * (Wick.ceiling n * (float n : ℝ)) := mul_left_comm ..
    simp only [eq]
    simpa [float,mul_assoc] using (Wick.rate 1).const_mul 2
  filter_upwards [lim.eventually (eventually_ge_atTop S.shape.slots.card),
    (eventually_all_finset D).mpr (fun t _ => lim.eventually (eventually_ge_atTop t.name)),
    v.ae_scale, v.legible,
    (rate.comp lim).eventually (gt_mem_nhds (half_pos p))] with i n k r l s
  refine frugal p ?_ n r s.le
  intro t a
  refine ⟨l.shape _ a,congrArg Draft.n (l.draft _ a),?_⟩
  obtain ⟨_,m,rfl⟩ := mem_image.mp a
  exact k _ m

lemma ae_two : ∀ᶠ i in U.f, scale (τ.design.seq i) ≤ 2 := by
  filter_upwards [v.ae_frugal one_pos] with _ f
  linarith [f.low]

end Choir
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme
