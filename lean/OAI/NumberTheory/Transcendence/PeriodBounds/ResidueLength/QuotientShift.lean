module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.StepComparison


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Arena

namespace QuotientMiddle

variable {Q K X : Type} [AddCommGroup Q]

/-- Adds `p` into a fresh register on the left (we use this sign). -/
def shearLeft (p : X → Q) : Equiv.Perm (Q × X) where
  toFun q := (q.1 + p q.2, q.2)
  invFun q := (q.1 - p q.2, q.2)
  left_inv _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ := Prod.ext (sub_add_cancel ..) rfl

variable {V : Type → Type*} [Wires V] [∀ X, MetricSpace (V X)] [∀ X, Space (V X)]
    [IsometricGates V] [Nice V]

lemma mid (a b m : V Q) (h : chord a b halfTime = m)
    (sgn : run (Equiv.neg Q) a = a)
    (hot : run (shear id) (a ⊠ b) = a ⊠ b)
    (warm : run (shear id) (m ⊠ m) = m ⊠ m) :
    chord (a ⊠ b) (run (shearLeft id) (a ⊠ b)) halfTime = m ⊠ m := by
  have alg : (shear id ⨟ shearLeft id ⨟ shear id : Q × Q ⇝ Q × Q) = swapG ⨟ idG ⨷ Equiv.neg Q := by
    apply Equiv.ext
    rintro ⟨u,v⟩
    change (u + (v-u), v-u-(u+(v-u))) = (v, -u)
    exact Prod.ext (by dsimp; abel) (by dsimp; abel)
  have hp := congrArg (fun e => run e (a ⊠ b)) alg
  rw [run_seq, hot, run_seq, run_seq, run_swap, run_par, sgn, run_id] at hp
  apply (isometry_run (shear (id : Q → Q))).injective
  rw [run_chord, hot, hp, warm, chord_pack a b b a, chord_halfTime_symm b, h]

lemma triple (e : X ≃ Q × K) (a b m : V Q) (x : V X) (c : V K)
    (cold : run e x = b ⊠ c)
    (h : chord (a ⊠ b) (run (shearLeft id) (a ⊠ b)) halfTime = m ⊠ m) :
    chord (a ⊠ x) (run (shearLeft (Prod.fst ∘ e)) (a ⊠ x)) halfTime =
      m ⊠ run e.symm (m ⊠ c) := by
  let g : Q × X ⇝ (Q × Q) × K := idG ⨷ e ⨟ invG assocG
  have eq : shearLeft (Prod.fst ∘ e) ⨟ g = g ⨟ shearLeft id ⨷ idG := by
    apply Equiv.ext
    rintro ⟨_,_⟩
    rfl
  have ga : run g (a ⊠ x) = (a ⊠ b) ⊠ c := by
    rw [run_seq, run_par, run_id, cold, run_inv_assoc]
  apply (isometry_run g).injective
  rw [run_chord, ← run_seq, eq, run_seq g, ga, run_par, run_id,
    chord_pack (a ⊠ b) _ c c, h]
  unfold g
  rw [run_seq, run_par, run_id, show e.symm = (invG e : Q × K ⇝ X) from rfl,
    run_inv', run_inv_assoc]
  simp

end QuotientMiddle

namespace Glow
open QuotientMiddle

variable [Digit] [Arena.Facts] {A : Arena} (G : Glow A)
  {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
  [AddCommGroup X] [AddCommGroup Q]

theorem record_bilevel_spec (e : X ≃ Q × K)
    (add : ∀ x y, (e (x+y)).1 = (e x).1 + (e y).1)
    {b m : ℝ} (hb : 0 ≤ b) (hm : b ≤ m) :
    Caps 0 (2*m-b) (run e.symm (A.anchor Q m ⊠ A.anchor K b)) ∧
    G.record (run e.symm (A.anchor Q m ⊠ A.anchor K b)) = G.bilevel e m b := by
  let t := 2*m-b
  have mt : m ≤ t := by unfold t; linarith
  have bt := hm.trans mt
  have m0 := hb.trans hm
  have t0 := hb.trans bt
  have top := A.caps_anchor (X := Q) t0 le_rfl
  have cold := A.caps_anchor (X := X) hb bt
  have cold' := A.caps_anchor (X := Q) hb bt
  have blend : chord (A.anchor Q t) (A.anchor Q b) halfTime = A.anchor Q m := by
    symm
    apply eq_chord
    · rw [A.dist_anchor, A.dist_anchor, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr mt), abs_of_nonneg (sub_nonneg.mpr bt), coe_halfTime]
      unfold t; exact le_of_eq (by ring)
    · rw [A.dist_anchor, A.dist_anchor, Real.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr bt), coe_halfTime]
      unfold t; exact le_of_eq (by ring)
  have yblend : chord (G.tile Q t) (G.tile Q b) halfTime = G.tile Q m := by
    rw [← G.record_anchor _ t0, ← G.record_anchor _ hb,
      ← G.record_chord top cold', blend, G.record_anchor _ m0]
  let e' : Q × X ≃+ Q × X :=
    { shearLeft (Prod.fst ∘ e) with
      map_add' := by
        rintro ⟨q,x⟩ ⟨r,y⟩
        refine Prod.ext ?_ rfl
        change q+r + (e (x+y)).1 = (q+(e x).1)+(r+(e y).1)
        rw [add]
        abel }
  have old := triple e _ _ _ (A.anchor X b) _
    ((A.run_anchor e _).trans (A.anchor_prod ..))
    (mid _ _ _ blend (A.run_anchor ..) (cold'.upper _) (by
      rw [← A.anchor_prod, A.run_anchor]))
  have young := triple e _ _ _ (G.tile X b) _
    ((G.run_tile e hb).trans (G.tile_prod _ _ hb))
    (mid _ _ _ yblend (G.run_tile _ t0)
      (by rw [← G.record_anchor Q hb]; exact G.record_upper cold')
      (by rw [← G.tile_prod Q Q m0, G.run_tile _ m0]))
  have p := top.pack cold
  have q := p.run e'
  have cp := p.chord q halfTime
  rw [old, caps_pack] at cp
  refine ⟨cp.2, ?_⟩
  unfold bilevel
  apply (isometry_pack_left (G.tile Q m)).injective
  dsimp only
  rw [← young, ← G.record_anchor Q m0, ← G.record_pack cp.1 cp.2,
    ← old, G.record_chord p q, G.record_run p e', G.record_pack top cold,
    G.record_anchor _ t0, G.record_anchor _ hb]

theorem record_bilevel (e : X ≃ Q × K)
    (add : ∀ x y, (e (x+y)).1 = (e x).1 + (e y).1)
    {b m : ℝ} (hb : 0 ≤ b) (hm : b ≤ m) :
    G.record (run e.symm (A.anchor Q m ⊠ A.anchor K b)) = G.bilevel e m b :=
  (G.record_bilevel_spec e add hb hm).2

theorem dist_record_read (e : X ≃ Q × K)
    (add : ∀ x y, (e (x+y)).1 = (e x).1 + (e y).1)
    {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    {x : A X} {u : ℝ} (hx : Caps (-b) u x) :
    dist (G.record (A.shift x b)) (G.bilevel e (t+b) b) =
      dist x (run e.symm (A.anchor Q t ⊠ A.anchor K 0)) := by
  obtain ⟨cp,eq⟩ := G.record_bilevel_spec e add hb (show b ≤ t+b by linarith)
  have c := hx.shift b
  rw [neg_add_cancel] at c
  rw [← eq, G.dist_record (c.mono le_rfl (le_max_left ..))
    (cp.mono le_rfl (le_max_right ..)), ← A.dist_shift_shift x _ b,
    ← A.run_shift, A.shift_pack, A.shift_anchor, A.shift_anchor, zero_add]

end Glow
end OAI.NumberTheory.Transcendence.PeriodBounds
