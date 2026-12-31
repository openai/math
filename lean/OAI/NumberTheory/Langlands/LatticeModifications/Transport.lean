module

public import OAI.NumberTheory.Langlands.LatticeModifications.Carry

/-! # Transport of chains along iso-jets -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} {w : List (Step n E)}
  {j : isoJet p k n E l A} {c : chain p k w A}

variable (j c) in
@[expose] def CanTransport : Prop := ∀ i, CanCarry j (c.v i)

lemma CanTransport.map (h : CanTransport j c) (φ : A ⟶ B) :
    CanTransport ((isoJet ..).map φ j) ((chain ..).map φ c) :=
  fun i => (h i).map φ

lemma CanTransport.src (h : CanTransport j c) : CanCarry j c.src := c.v_zero ▸ h 0
lemma CanTransport.tgt (h : CanTransport j c) : CanCarry j c.tgt :=
  c.v_last _ le_rfl ▸ h w.length

lemma canTransport (e : (src ..).app j = c.src)
    (le : (w.length : ℕ∞) + w.length ≤ l) : CanTransport j c := by
  intro i
  refine canCarry ?_ le
  rw [e]
  by_cases hi : w.length ≤ i
  · rw [c.v_last i hi]
    exact chain.near c
  · exact (c.within_v (fun _ _ _ => latSpace.Edge.near) i).mono (by omega)


lemma canShift_tgt (e : (src ..).app j = c.src) (le : m + w.length + w.length ≤ l) :
    CanShift m j c.tgt :=
  ⟨_, by rw [e]; exact chain.near c, le⟩

variable [Finite E]

lemma carry_congr {j' : isoJet p k n E l A} {L M : latSpace p k n E A}
    (e : j = j') (a : L = M) (h : CanCarry j L) (h' : CanCarry j' M) :
    carry j L h = carry j' M h' := by subst_vars; rfl

variable (j c) in
@[expose] def transport (h : CanTransport j c) : chain p k w A where
  src := carry j c.src h.src
  tgt := carry j c.tgt h.tgt
  v i := carry j (c.v i) (h i)
  v_zero := carry_congr rfl c.v_zero _ _
  v_last _ hi := carry_congr rfl (c.v_last _ hi) _ _
  edge i hi := edge_carry (c.edge i hi) _ _

@[simp] lemma transport_src (h : CanTransport j c) :
    (transport j c h).src = carry j c.src h.src := rfl

@[simp] lemma transport_tgt (h : CanTransport j c) :
    (transport j c h).tgt = carry j c.tgt h.tgt := rfl

@[simp] lemma transport_v (h : CanTransport j c) (i) :
    (transport j c h).v i = carry j (c.v i) (h i) := rfl

lemma transport_src_of (h : CanTransport j c) (e : (src ..).app j = c.src) :
    (transport j c h).src = (tgt ..).app j :=
  (carry_congr rfl e.symm _ (canCarry_src _)).trans (carry_src _)


lemma map_transport (φ : A ⟶ B) (h : CanTransport j c) :
    (chain ..).map φ (transport j c h) =
      transport ((isoJet ..).map φ j) ((chain ..).map φ c) (h.map φ) :=
  chain.ext fun i => map_carry φ (h i)

@[simp] lemma transport_ofGauge (L : latSpace p k n E A) (g h) :
    transport (ofGauge l L g) c h = (chain.ghostAc ..).act g c :=
  chain.ext fun _ => carry_ofGauge ..

lemma transport_rule (φ : A ⟶ B) (h : CanTransport j c)
    {N : latSpace p k n E B} {g} (e : (isoJet ..).map φ j = ofGauge l N g) :
    (chain ..).map φ (transport j c h) =
      (chain.ghostAc ..).act g ((chain ..).map φ c) :=
  chain.ext fun i => carry_rule φ (h i) e

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
