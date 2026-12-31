module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageAPI.Vchg
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.SwapMap

import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.OffsetLC

import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Crossing voltages

For either orientation of a charged quake we have exchange squares.
Voltage increments refer to these squares. In particular they are
unambiguous and locally constant, by the offset bound (all four corners
compared, so we use toll for the unseen side).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
open Exchange

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {s : Bool} {i j : S.Leg}

lemma leg_modifies (x : q.String s) (i) :
    (q.shape.step i).Modifies (q.tag (.inl i)).z (inlet x i) (outlet x i) := by
  have h := x.leg ((q.arr s).legEquiv.symm i)
  change (((q.arr s).profile.word.get _).Modifies (q.tag (.inl ((q.arr s).legEquiv _))).z ..) at h
  rw [(q.arr s).word_get,(q.arr s).legEquiv.apply_symm_apply] at h
  exact h

namespace Pair
variable (x : q.Pair)

lemma aux_eq (s : Bool) (i) : (x.string s).aux i = (x.string (!s)).aux i := by
  cases s
  · exact x.compat.1 i
  · exact (x.compat.1 i).symm

lemma lat_eq {i j} (e : Meets (q.arr s) (q.arr (!s)) i j) :
    (x.string s).lat i = (x.string (!s)).lat j := by
  cases s
  · exact x.compat.2 _ _ e
  · exact (x.compat.2 _ _ e.symm).symm

variable (h : Flip (q.arr s) (q.arr (!s)) i j)
include h

lemma corner_first :
    inlet (x.string (!s)) j = inlet (x.string s) i :=
  (x.lat_eq h.first).symm

lemma corner_last :
    outlet (x.string (!s)) i = outlet (x.string s) j :=
  (x.lat_eq h.last).symm

lemma corner_src :
    inlet (x.string s) j = outlet (x.string s) i :=
  congrArg _ h.middle.symm

lemma corner_dst :
    inlet (x.string (!s)) i = outlet (x.string (!s)) j :=
  congrArg _ h.symm.middle.symm

end Pair

abbrev Wr (s : Bool) (x : q.Pair) (i j : S.Leg) (d : S.ChangeSquare p) :=
  d.Wraps (q.shape.step i) (q.shape.step j) (q.tag (.inl i)) (q.tag (.inl j))
    (inlet (x.string s) i) (outlet (x.string s) i)
    (outlet (x.string s) j) (outlet (x.string (!s)) j)

lemma Pair.exists_wr (x : q.Pair) (h : Flip (q.arr s) (q.arr (!s)) i j) :
    ∃ d, Wr s x i j d := by
  refine Square.exists_wraps (leg_modifies ..) ?_ ?_ ?_
  · rw [← x.corner_src h]; exact leg_modifies ..
  · rw [← x.corner_first h]; exact leg_modifies ..
  · rw [← x.corner_dst h,← x.corner_last h]; exact leg_modifies ..

lemma Wr.flip {x : q.Pair} {d} (hd : Wr s x i j d)
    (h : Flip (q.arr s) (q.arr (!s)) i j) :
    Wr (!s) x j i d.swap := by
  unfold Wr
  rw [Bool.not_not,x.corner_first h,x.corner_last h]
  exact Square.Wraps.swap hd

lemma vfig_flip (ne : i ≠ j) (d : S.ChangeSquare p) :
    q.vfig j i d.swap = -q.vfig i j d := by
  funext k
  rw [Pi.neg_apply,vfig,vfig]
  by_cases e : k = Sum.inl i
  · simp [e,ne]
  · by_cases f : k = Sum.inl j
    · rw [ite_eq_right e,ite_eq_left f,ite_eq_left f,Square.swap_swap]
    · simp [e,f]

variable {c : ℝ}

lemma Toll.separates (h : q.Toll c) (hf : Flip (q.arr s) (q.arr (!s)) i j) :
    ∃ t, Separates (q.tag (.inl i)) (q.tag (.inl j)) t ∧ -Real.log ‖t‖ ≤ c := by
  rcases h.2 with o | ⟨a,b,hab,t,hs,hc⟩
  · cases s
    · exact (hf.no_plain o).elim
    · exact (hf.symm.no_plain o).elim
  cases s
  · obtain ⟨rfl,rfl⟩ := hf.unique hab
    exact ⟨_,hs,hc⟩
  · obtain ⟨rfl,rfl⟩ := hf.symm.unique hab
    exact ⟨_,hs.symm,hc⟩

/-- Depth at which voltages are unambiguous and locally constant. -/
def radius (S : FieldSetup F) (c : ℝ) := (S.n : ℝ) * c + 1 + c

lemma lt_radius (S : FieldSetup F) (hc : 0 ≤ c) : c < radius S c :=
  lt_add_of_pos_left c (by positivity)

variable [SwapAPI]

private lemma vfig_eq {g : S.clock.Panel → StringTag p} (h : q.Toll c)
    (ht : TagSynch (radius S c) q.tag g) (x : q.Pair) (y : ({q with tag := g} : l.Quake).Pair)
    (hx : Tags.String.Synch (radius S c) (x.string s) (y.string s))
    (hf : q.shape.Adjacent i j)
    {d d'} (h₁ : q.Wraps x i j d) (h₂ : ({q with tag := g} : l.Quake).Wraps y i j d') :
    q.vfig i j d = ({q with tag := g} : l.Quake).vfig i j d' := by
  obtain ⟨t,sep,hc⟩ := h.separates (s := false) hf
  let b := (S.n : ℝ) * c + 1
  have ha : S.n * (-Real.log ‖t‖) < b := lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) zero_lt_one
  have hc' := ht.mono (show b ≤ radius S c from le_add_of_nonneg_right h.1)
  have hF := (h.synch (d := b) ht x y s false hx).lat
  have hT := (h.synch (d := b) ht x y s true hx).lat
  funext k
  rw [vfig,vfig]
  refine if_congr Iff.rfl (Square.Wraps.offset_close h₁ h₂ sep ha (hc' _) (hc' _)
    (hF _) (hF _) (hF _) (hT _)) ?_
  refine if_congr Iff.rfl ?_ rfl
  exact congrArg Neg.neg (Square.Wraps.offset_close (Square.Wraps.swap h₁) (Square.Wraps.swap h₂)
    sep.symm ha (hc' _) (hc' _) (hF _) (hT _) (hF _) (hF _))

lemma Toll.atVoltage (h : q.Toll c) (x : q.Pair) :
    q.AtVoltage x (q.vchg x) := by
  apply vchg_of_exists
  rcases h.2 with ho | ⟨i,j,hf,-⟩
  · exact ⟨0, fun _ => rfl, fun _ => rfl, fun ha =>
      (Flip.no_plain (show Flip (q.arr false) (q.arr true) _ _ from ha) ho).elim⟩
  change Flip (q.arr false) (q.arr true) i j at hf
  obtain ⟨d,hw⟩ := x.exists_wr hf
  refine ⟨q.vfig i j d, fun ho => (hf.no_plain ho).elim,?_,?_⟩
  swap
  · intro i' j' d' ha hw'
    obtain ⟨rfl,rfl⟩ := hf.unique ha
    exact vfig_eq (s := false) h (.refl _) x x (.refl _) hf hw hw'
  · simp [vfig]

lemma Toll.vchg_synch {g : S.clock.Panel → StringTag p} (h : q.Toll c)
    (ht : TagSynch (radius S c) q.tag g) (x : q.Pair) (y : ({q with tag := g} : l.Quake).Pair)
    (hx : Tags.String.Synch (radius S c) (x.string s) (y.string s)) :
    q.vchg x = ({q with tag := g} : l.Quake).vchg y := by
  rcases h.2 with ho | ⟨i,j,hf,-⟩
  · exact (vchg_of_ordinary _ x ho).trans (vchg_of_ordinary _ y ho).symm
  have h' : ({q with tag := g} : l.Quake).Toll c :=
    h.perturb rfl (lt_radius S h.1) ht
  obtain ⟨_,hw⟩ := x.exists_wr (s := false) hf
  obtain ⟨_,hw'⟩ := y.exists_wr (s := false) hf
  exact ((h.atVoltage x).flip hf hw).trans ((vfig_eq h ht x y hx hf hw hw').trans
    ((h'.atVoltage y).flip hf hw').symm)

lemma Toll.signed_flip (h : q.Toll c) (x : q.Pair)
    (hf : Flip (q.arr s) (q.arr (!s)) i j)
    {d} (hd : Wr s x i j d) (k) :
    q.vchg x k * (if s then -1 else 1) = q.vfig i j d k := by
  cases s
  · rw [(h.atVoltage x).flip hf hd]
    exact mul_one _
  · rw [(h.atVoltage x).flip hf.symm (Wr.flip hd hf),vfig_flip hf.ne]
    exact (mul_neg_one _).trans (neg_neg _)

theorem prove_voltage : VoltageAPI where
  spec hh x := by
    obtain ⟨_,h⟩ := hh.toll
    exact h.atVoltage x
  wraps _ x _ _ h := x.exists_wr (s := false) h

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
