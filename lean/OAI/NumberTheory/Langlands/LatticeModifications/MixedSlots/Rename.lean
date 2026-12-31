module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column.Forecast

/-!
# Transfer the pressure formulas under relabeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {I : Type} {X Y : I → Type} {Ω : Type} [MeasurableSpace Ω]
    (e : ∀ i, X i ≃ Y i) (A : Assay X Ω) (B : Assay Y Ω)

abbrev renamePrice (g : Price X) : Price Y :=
  fun x => g ⟨x.1,(e x.1).symm x.2⟩

abbrev renameSample : Sample X ≃ Sample Y :=
  Equiv.piCongrRight (fun i => (e i).finsetCongr)

structure Compatible : Prop where
  prob : A.prob = B.prob
  mass : A.mass = B.mass
  unit : A.unit = B.unit
  W : A.W = B.W
  tier (n v) : v ∈ A.tier n ↔ ⟨v.1, e v.1 v.2⟩ ∈ B.tier n
  total (g z) : A.total g z = B.total (renamePrice e g) (renameSample e z)
  gap (g h u z) : A.gap g h u z =
    B.gap (renamePrice e g) (renamePrice e h) u (renameSample e z)

namespace Compatible

variable {A B e} (c : Compatible e A B) {q : Filter I} {r : I → Reading Ω}
include c

def arrays : A.arrays q ≃o B.arrays q where
  toEquiv := (renameSample e).subtypeEquiv <| by
    intro z
    simp only [Assay.arrays, Set.mem_ofPred_eq, renameSample, Equiv.piCongrRight_apply, Pi.map,
      Equiv.finsetCongr_apply, Equiv.coe_toEmbedding, Finset.card_map,
      Finset.forall_mem_map, c.tier, c.mass, c.unit]
  map_rel_iff' := by
    intro _ _
    exact forall_congr' fun _ => Finset.map_subset_map

lemma read : A.read = B.read := by funext R f; cases R <;> simp [Assay.read, c.prob]

lemma pressure (g) : A.pressure q r g = B.pressure q r (renamePrice e g) := by
  rw [Assay.pressure, Assay.pressure]
  refine .trans ?_ c.arrays.toEquiv.iSup_comp
  simp only [c.read, c.total]; rfl

lemma measures {a : Sample X → I → Ω → ℝ} {b : Sample Y → I → Ω → ℝ}
    (eql : ∀ z, a z = b (renameSample e z)) {d} (h : A.Measures q r a d) :
    B.Measures q r b d where
  integrable y := by
    obtain ⟨x,rfl⟩ := c.arrays.surjective y
    rw [← show a x = b (c.arrays x) from eql x, ← c.prob]
    exact h.integrable x
  array y := by
    obtain ⟨x,rfl⟩ := c.arrays.surjective y
    rw [← show a x = b (c.arrays x) from eql x, ← c.read]
    exact h.array x
  directed := by
    rw [← c.arrays.map_atTop, tendsto_map'_iff]
    simpa only [eql,c.read] using! h.directed

lemma regular {g} (h : A.Regular q r g) : B.Regular q r (renamePrice e g) where
  measures := c.pressure g ▸ c.measures (c.total g) h.measures
  upper y := by
    obtain ⟨x,rfl⟩ := c.arrays.surjective y
    simpa only [c.read,c.total,c.pressure] using! h.upper x

lemma difference (g h) :
    A.difference q r g h = B.difference q r (renamePrice e g) (renamePrice e h) := by
  funext u
  rw [Assay.difference,Assay.difference,c.pressure,c.pressure]

lemma relative {g h} (k : A.Relative q r g h) :
    B.Relative q r (renamePrice e g) (renamePrice e h) where
  regular₁ := c.regular k.regular₁
  regular₂ := c.regular k.regular₂
  regular u := c.regular (k.regular u)
  measures u hu := c.difference g h ▸ c.measures (c.gap g h u) (k.measures u hu)

open Wall

variable {R : Roster} {S : Shape R} {O : Ordnance S} {Z : O.Rig} {C : Column Z}

lemma forecast {f} (h : C.Forecast A q r f) : C.Forecast B q r (renamePrice e ∘ f) :=
  fun w =>
  { relative _ _ := c.relative ((h w).relative ..)
    rank g k u hu pos := by
      simpa only [Assay.Rank,c.difference] using! (h w).rank g k u hu pos
    comparison g k eq p t := by
      obtain ⟨a,b,d⟩ := (h w).comparison g k eq p t
      simp only [c.pressure,c.difference] at a b d
      exact ⟨a,b,d⟩ }

end Compatible
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
