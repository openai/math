module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.AfterChain
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Exactness on complexes from reading lengths

On a pointwise exact complex, split into successive positive triangles.
To each cokernel the length criterion still applies (we use its
presentation as the image of the next differential, so that the
calculation on masks just uses pullbacks). Thus get the expected
length on each programmed term and each programmed cokernel.
These lengths give exactness by additivity.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] {s : GridShape}
  {L : Layout S s} {C : TriCat.{0}} {E : Ac.{0}} [Abel E] {G : Grid s C E}
  {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Length criterion. -/
public structure Counts (a : Seed L G) (σ : Scale S R) (χ : C.ac → R)
    (p : Program (L.wire L.box)) (P : Cert (L.wire L.box)) : Prop where
  battery : σ.bat p.bat
  closed : P.Closed σ
  length {b : S} {U : Sb (L.wire L.box ⊗ₒ b)} {T : C.ac} {q : Mor (a.w b) T} :
    G.Epi q → (a.output q L.box).ker = a.real.sub U → P U →
      χ T = σ.ℓ (p.after U).quot

namespace Counts

open CategoryTheory.Langlands

variable [TensorExact S] {a : Seed L G} {σ : Scale S R} {χ : C.ac → R}
  {p : Program (L.wire L.box)} {P : Cert (L.wire L.box)}


variable (c : a.Counts σ χ p P) (h : a.Good σ)
variable (add : ∀ {X Y Z : C}, C.ext X Y Z →
  χ (C.pack Y) = χ (C.pack X) + χ (C.pack Z))
include c h add

public theorem chain {b : ℕ → S} {T : ℕ → C.ac}
    {f : ∀ n, Mor (b n) (b (n+1))} {d : ∀ n, Mor (T n) (T (n+1))}
    {U : ∀ n, Sb (L.wire L.box ⊗ₒ b n)} {q : ∀ n, Mor (a.w (b n)) (T n)}
    (hq : ∀ n, G.Epi (q n))
    (mask : ∀ n, (a.output (q n) L.box).ker = a.real.sub (U n))
    (cert : ∀ n, P (U n))
    (ex : G.Pointwise d)
    (sq : ∀ n, q n ≫ₐ d n = a.w.map (f n) ≫ₐ q (n+1)) :
    σ.ℓ.NExactMod (fun n => p.wire ◁ₐ f n) (fun n => p.after (U n)) := by
  have before : σ.ℓ.NExactMod (fun n => L.wire L.box ◁ₐ f n) U := by
    rw [← h.detector.exactMod_iff]
    exact (ExactMod.quotient_iff (fun n => a.output (q n) L.box)
      (fun n => (a.run _ _).hom_epic.seq ((hq n).epic L.box))
      mask (fun n => by rw [map_output, ← sq, output_seq])).mpr (ex L.box)
  obtain ⟨Z,k,r,-,pos,t,l⟩ := h.grid.split (fun n => (hq n).target) ex
  have short n := h.grid.short (t n) (pos _) (pos _)

  apply p.chain h.detector c.battery before
  have cost n : χ (Z (n+1)) =
      σ.ℓ (p.after ((L.wire L.box ◁ₐ f n).pull (U (n+1)))).quot := by
    have epi : G.Epi (r n) := ⟨(hq n).target,pos _,fun _ => (short n _).epic⟩
    refine c.length ((hq n).seq epi) ?_ (c.closed.pull _ (cert _))
    rw [h.exact.sub_pull, ← mask, ← Mor.ker_seq, map_output,
      ← sq, ← l, ← Mor.seq_assoc, output_seq _ _ (k (n+1)),
      Mor.ker_seq,(short (n+1) L.box).monic.ker,Mor.pull_bot]
  dsimp only
  intro n
  rw [← c.length (hq (n+1)) (mask _) (cert _), ← cost, ← cost]
  exact (add (t _).ext).symm

public theorem valid : a.Valid σ χ p P where
  battery := c.battery
  closed := c.closed
  length pres := c.length pres.epi (pres.ker _)
  exact U d pos cert ex := by
    choose T q pres using pos
    obtain ⟨_,hd,sq⟩ := (h.chain U d pres).mp ex
    exact c.chain h add (fun n => (pres n).epi) (fun n => (pres n).ker _) cert hd sq

end Counts
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed
