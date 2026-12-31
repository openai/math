module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! # Tape support. Mirrors `Storage`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {p q r s : Batch M.N} {a b : Region M} {U : UFrame I}

namespace Tape

/-- Interpret via trivial mask machine. -/
private def bareM (M : Machine I) : Machine I where
  bench := M.bench
  R := M.R

private def asMX (f : Tape M p q) : MX (bareM M) p q := fun i _ => f.val i

private theorem via {f : Tape M p q} : (asMX f).Uses (M := bareM M) U a ↔ f.Uses U a :=
  ⟨fun h => Eventually.mono h fun _ k => k (), fun h => Eventually.mono h fun _ k _ => k⟩

theorem uses_id : (Tape.id M p).Uses U a :=
  via.mp (MX.uses_id (M := bareM M) (p := p))

theorem uses_top (f : Tape M p q) : f.Uses U (fun _ => ⊤) :=
  .of_forall fun i _ _ => (M.bench i).s.supports_top _

theorem eq_of_same {f g : Tape M p q} (h : ∀ U, f.Same U g) : f = g := by
  apply ext
  intro i
  exact h ⟨pure i⟩

namespace Uses

variable {f g : Tape M p q}

theorem seq {g : Tape M q r} (h : f.Uses U a) (k : g.Uses U a) :
    (f.seq g).Uses U a :=
  via.mp ((via.mpr h).seq (via.mpr k))

theorem wl (h : f.Uses U a) (r) : (f.wl r).Uses U a :=
  via.mp ((via.mpr h).wl r)

theorem wr (h : f.Uses U a) (r) : (f.wr r).Uses U a :=
  via.mp ((via.mpr h).wr r)

theorem congr (h : f.Uses U a) (e : f.Same U g) : g.Uses U a := by
  filter_upwards [h, e] with i h e
  rw [← e]; exact h

theorem mono (h : f.Uses U a) (e : ∀ᶠ i in U.f, a i ≤ b i) :
    f.Uses U b :=
  via.mp ((via.mpr h).mono e)

theorem interchange {g : Tape M r s} (h : f.Uses U a) (k : g.Uses U b)
    (d : ∀ᶠ i in U.f, Disjoint (a i) (b i)) :
    ((f.wr r).seq (g.wl q)).Same U ((g.wl p).seq (f.wr s)) := by
  filter_upwards [(via.mpr h).interchange (via.mpr k) d] with i e
  exact e ()

end Uses

/-- Support-free, strictly (every year). -/
def Clear (f : Tape M p q) := ∀ (U : UFrame I) (a : Region M), f.Uses U a

theorem clear_id : (Tape.id M p).Clear := fun _ _ => uses_id

namespace Clear

variable {f : Tape M p q}

theorem seq {g : Tape M q r} (h : f.Clear) (k : g.Clear) : (f.seq g).Clear :=
  fun U a => (h U a).seq (k U a)

theorem wl (h : f.Clear) (r) : (f.wl r).Clear :=
  fun U a => (h U a).wl _

theorem wr (h : f.Clear) (r) : (f.wr r).Clear :=
  fun U a => (h U a).wr _

theorem left (h : f.Clear) (g : Tape M r s) :
    (f.wr r).seq (g.wl q) = (g.wl p).seq (f.wr s) :=
  eq_of_same fun U =>
    (h U fun _ => ⊥).interchange g.uses_top (.of_forall fun _ => disjoint_bot_left)

theorem right (h : f.Clear) (g : Tape M r s) :
    (g.wr p).seq (f.wl s) = (f.wl r).seq (g.wr q) :=
  eq_of_same fun U =>
    g.uses_top.interchange (h U fun _ => ⊥) (.of_forall fun _ => disjoint_bot_right)

end Clear

end Tape

theorem Rib.clear_band (d : Rib p q) : d.band.Clear :=
  fun _ _ => Tape.via.mp (Rib.uses_hom (M := Tape.bareM M) d)

theorem Rib.clear_rewind (d : Rib p q) : d.rewind.Clear :=
  fun _ _ => Tape.via.mp (Rib.uses_inv (M := Tape.bareM M) d)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
