module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cable.Certify
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Cable transmission implies validity
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cable.Live

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] {s : GridShape}
variable {L : Layout S s}
variable {C : TriCat.{0}} {E H : Ac.{0}} [Abel E] [Abel H] {G : Grid s C E}
variable {a : Seed L G} {p : Program (L.wire L.box)}
variable {R : Type*} [AddCommMonoid R] [PartialOrder R]
variable {c : Cable a p H} {σ : Scale S R} {l : Length H R} {χ : C.ac → R}

omit [Abel E] [Abel H] in
lemma natural (c : Cable a p H) {v w : S} (f : Mor v w) :
    c.raw.map (p.wire ◁ₐ f) ≫ₐ c.send w =
      c.send v ≫ₐ c.mu.map (a.w.map (p.bat ◁ₐ f)) := by
  have nat :
      c.raw.map (p.wire ◁ₐ f) ≫ₐ (c.bridge.app w).inv =
        (c.bridge.app v).inv ≫ₐ c.loc.map (a.real.map (L.wire L.box ◁ₐ p.bat ◁ₐ f)) :=
    c.bridge.symm.natural f
  rw [send, ← Mor.seq_assoc, nat, Mor.seq_assoc,
    ← Mor.seq_assoc (c.loc.map _), ← AF.map_seq, a.run_natural, AF.map_seq,
    send, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, ← c.d.natural]
  rfl


variable (h : c.Live σ l χ)
include h

lemma push_kernel {Y Z : C.ac} {q : Mor Y Z} (hq : G.Epi q) :
    (c.d.app Y).push (c.loc.sub ((G.eval L.box).map q).ker) = (c.mu.map q).ker := by
  obtain ⟨X,f,t,hf⟩ := h.seed.grid.kernel hq
  have nat : c.loc.map ((G.eval L.box).map f) ≫ₐ c.d.app Y =
      c.d.app X ≫ₐ c.mu.map f :=
    c.d.natural f
  rw [← (h.seed.grid.short t hf.source hq.target L.box).exact.range,
    h.loc.sub_range, ← Mor.range_seq, nat, Mor.range_seq,
    (h.epic hf.source).range,Mor.push_top,(h.short t hf.source hq.target).exact.range]

lemma transmit {v : S} {T : C.ac} {U : Sb (L.wire L.box ⊗ₒ v)}
    {q : Mor (a.w (p.bat ⊗ₒ v)) T}
    (hq : G.Epi q) (mask : (a.output q L.box).ker = a.real.sub (amp p.bat U))
    (hc : c.cert U) :
    (c.send v ≫ₐ c.mu.map q).Epic ∧
    (c.send v ≫ₐ c.mu.map q).ker = c.raw.sub (p.after U) := by
  constructor
  · obtain ⟨X,f,t,hf⟩ := h.seed.grid.kernel hq
    exact Mor.Epic.seq ((c.bridge.app v).inv_epic.seq
      ((h.loc.map_epic (a.run L.box _).hom_epic).seq (h.epic hq.source)))
      (h.short t hf.source hq.target).epic

  · have sendKernel :
        (c.send v).push (c.literalCut U) = (c.mu.map q).ker := by
      rw [← hc, internalCut, ← Mor.seq_push,
        send, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq,
        h.seed.exact.seq_sub, ← mask, Seed.output, Mor.ker_seq,
        Mor.seq_push, ← h.loc.sub_push, (a.run _ _).hom_epic.push_pull,
        h.push_kernel hq]
    rw [Mor.ker_seq, ← sendKernel, Mor.pull_push, h.kernel,
      Program.after, h.raw.exact.sub_sup]
    rfl

public lemma earn {v : S} {T : C.ac} {U : Sb (L.wire L.box ⊗ₒ v)}
    {q : Mor (a.w (p.bat ⊗ₒ v)) T}
    (e : G.Epi q) (mask : (a.output q L.box).ker = a.real.sub (amp p.bat U))
    (hc : c.cert U) : χ T = σ.ℓ (p.after U).quot := by
  obtain ⟨epi,ker⟩ := h.transmit e mask hc
  rw [h.value e.target, ← l.rk_epic epi, l.rk_eq_quot_ker, ker,
    l.isIso (h.raw.exact.rightExact.quotComp_isIso _), h.length]

variable [IsCancelAdd R] [TensorExact S]

lemma amp_chain (X : S) {v : ℕ → S} {d : ∀ n, Mor (v n) (v (n+1))}
    {U : ∀ n, Sb (X ⊗ₒ v n)}
    (e : σ.ℓ.NExactMod (fun n => X ◁ₐ d n) U) :
    σ.ℓ.NExactMod (fun n => X ◁ₐ p.bat ◁ₐ d n) (fun n => amp p.bat (U n)) := by
  have t : σ.ℓ.NExactMod (fun n => p.bat ◁ₐ X ◁ₐ d n) (fun n => (tLeft p.bat).sub (U n)) :=
    (h.raw.endo_iff _ (tLeft_exact p.bat) (fun _ => σ.len _ h.battery)).mpr e
  exact (h.raw.epi_iff _ (fun n => (cross X p.bat (v n)).hom_epic)
    (fun _ => (amp_eq ..).symm) (fun _ => cross_nat ..)).mpr t

public theorem valid : a.Valid σ χ p c.cert where
  battery := h.battery
  closed := h.closed
  length := by
    intro v U T q hq hc
    obtain ⟨q',hq'⟩ := h.seed.amplify h.battery hq
    exact h.earn hq'.epi (hq'.ker _) hc
  exact := by
    intro v U d pos cert e
    choose T q hq using fun n => h.seed.positive_amp h.battery (pos n)
    obtain ⟨g,eg,sq⟩ := (h.seed.chain _ (fun n => p.bat ◁ₐ d n) hq).mp
      (fun i => h.amp_chain _ (e i))
    have t := h.seed.grid.split_exact (fun n => (hq n).epi.target) eg c.mu
      (fun f => h.short f)
    have send n := h.transmit (hq n).epi ((hq n).ker _) (cert n)
    rw [← h.raw.exactMod_iff]
    refine (ExactMod.quotient_iff _ (fun n => (send n).1)
      (fun n => (send n).2) (fun n => ?_)).mpr t
    rw [← Mor.seq_assoc, natural,Mor.seq_assoc,Mor.seq_assoc,
      ← AF.map_seq,← AF.map_seq,sq]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cable.Live
