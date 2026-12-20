module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Cipher.Tooth
public import OAI.NumberTheory.RankCircuits.Cipher.Fold
public import OAI.NumberTheory.RankCircuits.Ramp.Pick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth Ramp Tunnel Arena.Pt
open scoped Rack

namespace Rotor
section
variable (E : EC.Env) (a : Row) (j : ℕˢ)

@[internal] def ellN := (std E.ℓ : ℕˢ)
instance : NeZero (ellN E) := ⟨by standardize; exact NeZero.ne _⟩

abbrev Gem := EC.HGrid (ellN E)

theorem gem_info : info (Gem E) = bitMass E := by
  unfold Gem
  rw [info_grid]
  unfold bitMass
  standardize; rfl

@[internal] def cog : Packet E ⟶ᵢ Gem E :=
  ★[u := job E](fun p => Rack.Mill.cog u a j p.2.2.1)

theorem cog_letter : hFactors (cog E a j) (letterbook E) := by
  standardize; exact fun _ _ h => congrArg (Rack.Mill.cog _ _ _) h

private theorem stowed {r : Rack} {u : EC.Job E} {a b : r.Row} {j}
    (w : b ≠ a) :
    Rack.Stows b (fun p => Rack.Mill.cog u a j p.2.2.1) := by
  intro ρ k p q
  have e (p : r.Packet u) :
      Rack.Mill.cog u a j (Rack.advance ρ p).2.2.1 = Rack.Mill.cog u a j p.2.2.1 := by
    suffices z : (Rack.advance ρ p).2.2.1 a = p.2.2.1 a by
      exact congrArg (fun x => tooth _ (Rack.Mill.scaled u a j x)) z
    change p.2.2.1 a + r.chop u a.1 (∑ c, Rack.signal p.1 p.2.1 c • ρ (a,c)) = _
    simp [k (a,_) (Ne.symm w)]
  exact Iff.of_eq (congrArg₂ Eq (e p) (e q))

theorem cog_stows {b} (w : b ≠ a) : Stows b (cog E a j) := by
  standardize with w; exact stowed _ w

variable (h : j < heightN E (rowLevel a))

include h in
theorem cog_uniform : hUniform (cog E a j) := by
  standardize with h
  exact ((Uniform.snd.comp Uniform.snd).comp Uniform.fst).comp (Rack.Mill.cog_cover _ _ _ h).uniform

@[internal] def toothBatch : Batch := ★[h:=batchCount_pos](⟨0,h⟩)

variable (t : ℝˢ)
@[internal] def gearing (h : j < heightN E (rowLevel a)) (s : BitSlot) : Strip E (Gem E) :=
  ★[u:=job E,w:=toothBatch](Rack.Mill.gears u a j h s w)

@[internal] def gears (h : j < heightN E (rowLevel a)) (t : ℝˢ) : Strip E (Gem E) :=
  gearing E a j h (pick E a t j)

local notation "G" => gears E a j h t

theorem gears_ready : (G).Ready := by standardize; exact Rack.Mill.ready ..

include h in
theorem terse_index : Terse j := by
  let u : HFin (heightN E (rowLevel a)) := ★(⟨j,h⟩)
  have : Terse u := terse_card (by brief) (by rw [hcard_hFin]; trop) u
  rw [show j = hval u by standardize; rfl]
  brief

@[brief] theorem terse_gears : Terse G := by
  suffices f : ∀ s : BitSlot, Terse (gearing E a j h s)
    from f (pick E a t j)
  intro s; brief [terse_index _ _ _ h]

theorem gears_read : ∃ d, (G).Reads (cog E a j) d ∧ Terse d := by
  suffices f : ∀ s : BitSlot,
      ∃ d, Strip.Reads (gearing E a j h s) (cog E a j) d ∧ Terse d
    from f (pick E a t j)
  intro s
  refine ⟨★[u:=job E,w:=toothBatch](Classical.choose (Rack.Mill.reads u a j h s w)),?_,?_⟩
  · standardize; exact Classical.choose_spec (Rack.Mill.reads ..)
  brief [terse_index _ _ _ h]

theorem gears_span : ((G).step : ℝˢ) = side E (rowLevel a) / primeBase E ^ j := by
  apply (eq_div_iff (by standardize; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne _)))).mpr
  suffices k : (G).step * (ellN E) ^ j = sideN E (rowLevel a) by
    standardize with k; exact_mod_cast k
  standardize with h; exact Rack.Mill.turnSpan_eq _ _ _ h

theorem gears_paid {f : Fuel} (m : f.Has a t) (hot : 0 < due E (maskP E a t) j) : (G).Paid f := by
  refine ⟨(gears_ready ..).1,fun i p s => ?_⟩
  have l : ifst p = a ∧ ∃ b, isnd p = bitCol b ∧ bitSlot b = pick E a t j := by
    standardize with s; exact Rack.Mill.locate _ _ _ _ _ _ s
  obtain ⟨e,b,u,k⟩ := l
  rw [e,u,gears_span]
  exact ⟨t,m,by rtrop [price_pos E a t (bitCol b),pick_bound E a t j hot b k]⟩

end

variable
  {z : Archive} [z.Ukulele] [z.Printer] [z.PrinterOK] [z.Weld]
set_option linter.unusedSectionVars false

variable (z) (a : Row) (j : ℕˢ) (h : j < heightN z.E (rowLevel a)) (t : ℝˢ)

theorem gears_meter : Strip.Meter (gears z.E a j h t) (temp (tau (pick z.E a t j))) := by
  refine ⟨gears_ready ..,by brief,by brief,by rw [gem_info]; trop,(temp_bounds _).1,(temp_bounds _).2,?_⟩
  have d := z.shadow_distance (gears z.E a j h t).hide (pick z.E a t j)
    (by standardize; exact fun _ k => Rack.Mill.hide _ _ _ _ _ _ k)
  have c : hcard (ISub (gears z.E a j h t).hide) = maskCount * 2 := by
    standardize; exact Rack.Mill.card_hide ..
  rw [c] at d
  rw [show ((maskCount * 2 : ℕˢ) : ℝˢ) = maskCount * 2 by standardize; simp,
    maskCount_cast,mul_assoc breadth] at d
  rw [gem_info,bitMass]
  rtrop

open Archive
theorem gears_before {b k} (w : b = a → j < k) {i x y}
    (m : (gears z.E a j h t).mat i x y ≠ 0) :
    (z.rayCast (cog z.E b k)) x = (z.rayCast (cog z.E b k)) y := by
  obtain ⟨η,s,rfl⟩ := veil_support m
  rw [rayCast_apply, rayCast_apply,seen_actorShift]
  apply z.penRay_eq (binned_advance _)
  standardize with w s
  intro u v; dsimp only
  rw [Rack.Mill.before _ _ _ _ _ _ w s u,Rack.Mill.before _ _ _ _ _ _ w s v]

end Rotor
end Cipher
end OAI.NumberTheory.RankCircuits
