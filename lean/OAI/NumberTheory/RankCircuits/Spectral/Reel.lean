/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Toe

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} {V : (C.views g).Obj}
  {n : ℕˢ} [G.Small (HFin n)] [g.Small (HFin n)]

private theorem reel_mod (d : ℕˢ) (h : d < n) : g.Mod d := by
  have m := g.small_mod (HFin n)
  rw [hcard_hFin] at m
  have l : (d : ℝˢ) ≤ n := by standardize with h; exact_mod_cast h.le
  trop only [l,m]

/-- Packed with offsets. -/
def Reel (p : (V.rack (HFin n)).Pt) (τ : g.R) (P : V.Pt) : Prop :=
  p.Packed (fun i => P.shift (g.res (hval i) * τ))

theorem reel [(C.views g).BoxCompact] [Nonempty (HFin n)]
    (P : V.Pt) {τ} (h : 0 ≤ τ) :
    ∃ p : (V.rack (HFin n)).Pt, p.Reel τ P := by
  obtain ⟨b,-,box⟩ := P.exists_box
  have m (i : HFin n) : g.Mod (hval i) :=
    reel_mod _ (show hval i < n by standardize; exact i.isLt)
  change ∃ p, Packed p (fun i => P.shift (g.res' _ (m i) * τ))
  refine pack _ (-b) (fun i => box.1.trans ?_)
  exact (shift_zero P).ge.trans
    (shift_mono le_rfl (mul_nonneg (by rtrop [m i]) h))

variable {p q : (V.rack (HFin n)).Pt} {τ : g.R} {P Q : V.Pt}

omit [G.Small (HFin n)] in
private theorem offset_entry {a : V.Edge} {d : ℕˢ}
    (h : P.Entry a (Q.shift (g.res d * τ))) {i j : HFin n}
    (e : hval i + d = hval j) :
    (P.shift (g.res (hval i) * τ)).Entry a (Q.shift (g.res (hval j) * τ)) := by
  have mi : g.Mod (hval i) :=
    reel_mod _ (show hval i < n by standardize; omega)
  have md : g.Mod d := reel_mod _ (show d < n by standardize with e; omega)
  have r : (hval j : ℝˢ) = d + (hval i : ℝˢ) := by
    standardize with e; rw [← e, Nat.cast_add, add_comm]
  rw [r, Scale.res_add md mi, add_mul, ← shift_shift]
  exact h.shift _

theorem Reel.hop (hp : p.Reel τ P) (hq : q.Reel τ Q)
    {a : V.Edge} {d : ℕˢ} (h : P.Entry a (Q.shift (g.res d * τ))) :
    p.Entry (V.hop n a d) q := by
  apply (V.entry_tiles _ hp hq).mpr
  intro i j; rw [V.tile_hop]; split
  · exact offset_entry h ‹_›
  exact Entry.zero

theorem Reel.hop_zero (hp : p.Reel τ P) (hq : q.Reel τ Q)
    {a : V.Edge} (h : P.Entry a Q) :
    p.Entry (V.hop n a 0) q :=
  hp.hop hq (by simpa)

theorem Reel.toe (hp : p.Reel τ P) (hq : q.Reel τ Q)
    {f : ℕˢ → V.Edge} (l : Legal f := by legal) :
    p.Entry (V.toe n f) q ↔ ∀ d < n, P.Entry (f d) (Q.shift (g.res d * τ)) := by
  rw [V.entry_tiles _ hp hq]
  constructor
  · intro h d hd
    obtain ⟨i,j,hi,hj⟩ : ∃ i j : HFin n, hval i = 0 ∧ hval j = d := by
      standardize with hd; exact ⟨⟨0,by omega⟩,⟨d,hd⟩,rfl,rfl⟩
    specialize h i j
    rw [V.tile_toe (l := l), hi,hj,ite_eq_left (by standardize; omega)] at h
    simpa using h
  · intro h i j
    rw [V.tile_toe (l := l)]
    split
    · rename_i e
      exact offset_entry (h _ (by standardize; omega)) (by standardize with e; omega)
    exact Entry.zero

end OAI.NumberTheory.RankCircuits.Arena.Pt
