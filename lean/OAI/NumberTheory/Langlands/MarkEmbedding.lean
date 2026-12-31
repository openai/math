module

public import OAI.NumberTheory.Langlands.Mark.Rename
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding.WireAct

/-!
# Embedding the wire supply

Wire embeddings act on all circuits since every circuit has finite support.
Here we record compatibility with circuit composition, support, action
on any nominal object and finite marker permutations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mark

open ArithmeticIntersections.Packet

theorem Circuit.supported (c : Circuit) : Supported c :=
  let ⟨_, hf, hc⟩ := c.exists_moves
  ⟨_, .of_finite hf, hc.supports⟩

variable {s : Set Wire} {c : Circuit}

theorem Moves.act (h : Moves s c) (e : WireEmbedding) : Moves (e '' s) (e.act c : Circuit) := by
  obtain ⟨t, ht, hc⟩ := c.exists_moves
  have hl := Local.of_finite (ht.inter_of_left s)
  obtain ⟨g, hg⟩ := e.exists_sym hl
  rw [e.act_eq hl (hc.inter h).supports hg]
  apply ((hc.inter h).smul g).mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, hw.2, (hg _ hw).symm⟩

end OAI.NumberTheory.Langlands.Mark

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding

open Mark

variable (e : WireEmbedding)

/-- Transport circuits. -/
def mapCircuit : Circuit →* Circuit where
  toFun := e.act
  map_one' := by
    obtain ⟨g, hg⟩ := e.exists_act_eq (Circuit.supported 1)
    rw [hg]
    exact Circuit.ext fun x => by simp only [Circuit.smul_apply, Circuit.one_apply, smul_inv_smul]
  map_mul' b c := by
    have h := e.act_map (b.supported.prod c.supported) (fun p => p.1 * p.2) (fun g =>
      Circuit.ext (fun x => by
        change ((g • b) * (g • c)) x = (g • (b * c)) x
        simp only [Circuit.mul_apply, Circuit.smul_apply, inv_smul_smul]))
    rw [e.act_prod b.supported c.supported] at h
    exact h

theorem mapCircuit_apply (c) : e.mapCircuit c = e.act c := rfl

theorem act_circuit {X : Type*} [MulAction Sym X] [MulAction Circuit X] [Compatible X]
    {x : X} (c : Circuit) (hx : Supported x) :
    e.act (c • x) = e.act c • e.act x := by
  have h := e.act_map (c.supported.prod hx) (fun p => p.1 • p.2)
    (fun g => (smul_circuit_smul g c x).symm)
  rw [e.act_prod c.supported hx] at h
  exact h

variable {s : Set Wire} {g k : Sym}

theorem mapSym_fix (hg : ∀ w, w ∉ s → g • w = w) :
    ∀ w, w ∉ e '' s → e.mapSym g • w = w := by
  intro w hw
  by_cases h : w ∈ Set.range e
  · obtain ⟨u, rfl⟩ := h
    rw [mapSym_smul_apply, hg u (fun hu => hw ⟨_, hu, rfl⟩)]
  · exact e.mapSym_smul_of_notMem g w h

theorem mapSym_eq (hg : ∀ w, w ∉ s → g • w = w) (hk : ∀ w ∈ s, k • w = e w) :
    e.mapSym g = k * g * k⁻¹ := by
  rw [← mul_left_inj k, inv_mul_cancel_right]
  have h (w : Wire) : (e.mapSym g * k) • w = (k * g) • w := by
    rw [mul_smul, mul_smul]
    by_cases hw : w ∈ s
    · have h' : g • w ∈ s := by
        by_contra h
        apply h; rwa [show g • w = w from MulAction.injective g (hg _ h)]
      rw [hk w hw, mapSym_smul_apply, hk _ h']
    · rw [hg w hw, e.mapSym_fix hg]
      rintro ⟨u, hu, he⟩
      exact hw ((MulAction.injective k ((hk u hu).trans he)) ▸ hu)
  exact funext fun t => Equiv.ext fun a => congrArg Wire.copy (h ⟨t, a⟩)

theorem act_rename {c : Circuit} (hs : Local s) (hg : ∀ w, w ∉ s → g • w = w)
    (h : ∀ x, g • x = c x) (x : Config) : e.mapSym g • x = (e.act c : Circuit) x := by
  have hc : Moves s c := by
    rw [show c.app = (fun x => g • x) from funext (fun x => (h x).symm)]
    exact moves_smul hg
  obtain ⟨k, hk⟩ := e.exists_sym hs
  rw [e.act_eq hs hc.supports hk, e.mapSym_eq hg hk, Circuit.smul_apply, mul_smul, mul_smul, h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding
