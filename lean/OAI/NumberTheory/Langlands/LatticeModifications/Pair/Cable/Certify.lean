module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.Length.Detects.NExactBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cylinder
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Cable certification

A mask is certified for a cable if its two readings agree in the
environment. Here are hypotheses on an abstract cable making the
certification closed. Later these will imply validity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] {s : GridShape}
variable {L : Layout S s}
variable {C : TriCat.{0}} {E H : Ac.{0}} [Abel E] [Abel H] {G : Grid s C E}
variable {a : Seed L G} {p : Program (L.wire L.box)}
variable {R : Type*} [AddCommMonoid R] [PartialOrder R]

namespace Cable

variable (c : Cable a p H) (σ : Scale S R) (l : Length H R) (χ : C.ac → R)

def cert : Cert (L.wire L.box) := fun _ U => c.internalCut U = c.literalCut U

structure Live : Prop where
  seed : a.Good σ
  loc : c.loc.Exact
  raw : σ.ℓ.Detects c.raw
  length (v) : l (c.raw v) = σ.ℓ v
  value {X} : G.Pos X → χ X = l (c.mu X)
  battery : σ.bat p.bat
  kernel : c.Kernel
  amplify {B v : S} {U : Sb (L.wire L.box ⊗ₒ v)} :
    σ.bat B → c.cert U → c.cert (amp B U)
  epic {X} : G.Pos X → (c.d.app X).Epic

  short {X Y Z : C.ac} {f : Mor X Y} {g : Mor Y Z} :
    C.tri f.untri g.untri → G.Pos X → G.Pos Z →
      ShortExactA (c.mu.map f) (c.mu.map g)

namespace Live

open CategoryTheory.Langlands

variable {c σ l χ} [TensorExact S] (h : c.Live σ l χ)
include h

omit [TensorExact S] in
private lemma loc' : (a.real.seq c.loc).Exact :=
  h.seed.exact.seq h.loc

private lemma pull {v w : S} (f : Mor v w) {U : Sb (L.wire L.box ⊗ₒ w)}
    (hu : c.cert U) : c.cert ((L.wire L.box ◁ₐ f).pull U) := by
  have nat :
      c.raw.map (p.wire ◁ₐ f) ≫ₐ (c.bridge.app w).inv =
        (c.bridge.app v).inv ≫ₐ (a.real.seq c.loc).map (L.wire L.box ◁ₐ p.bat ◁ₐ f) :=
    c.bridge.symm.natural f
  unfold cert internalCut literalCut at hu ⊢
  rw [amp_eq,left_pull,← Mor.seq_pull,← cross_nat, Mor.seq_pull,
    ← amp_eq,h.loc'.sub_pull,
    IsoA.push_eq_pull,← Mor.seq_pull, ← nat, Mor.seq_pull, ← IsoA.push_eq_pull, hu,
    ← h.raw.exact.sub_pull,← Mor.seq_pull, assoc_wl, ← Mor.seq_pull]

omit [Abel S] [TensorExact S] h in
private lemma assoc_inv (X Y : S) {v w : S} (f : Mor v w) :
    X ◁ₐ Y ◁ₐ f ≫ₐ (tAssoc _ _ _).inv = (tAssoc _ _ _).inv ≫ₐ (X ⊗ₒ Y) ◁ₐ f := by
  simpa only [tMap_aid] using tAssoc_inv_nat (aid X) (aid Y) f

private lemma push {v w : S} (f : Mor v w) {U : Sb (L.wire L.box ⊗ₒ v)}
    (hu : c.cert U) : c.cert ((L.wire L.box ◁ₐ f).push U) := by
  have nat :
      (a.real.seq c.loc).map (L.wire L.box ◁ₐ p.bat ◁ₐ f) ≫ₐ (c.bridge.app w).hom =
        (c.bridge.app v).hom ≫ₐ c.raw.map (p.wire ◁ₐ f) :=
    c.bridge.natural f
  unfold cert internalCut literalCut amp at hu ⊢
  rw [left_push, ← Mor.seq_push, cross_nat, Mor.seq_push, h.loc'.sub_push,
    ← Mor.seq_push, nat, Mor.seq_push, hu,
    ← h.raw.exact.sub_push, IsoA.pull_eq_push, IsoA.pull_eq_push,
    ← Mor.seq_push, ← Mor.seq_push, assoc_inv]


variable [IsCancelAdd R]

lemma closed : c.cert.Closed σ where
  pull := h.pull
  push := h.push
  amplify := h.amplify
  sup := by
    unfold cert internalCut amp literalCut
    intro v U V hu hv
    rw [(tLeft_exact _).sub_sup, Mor.push_sup,h.loc'.sub_sup,Mor.push_sup, hu,hv,
      (tAssoc _ _ _).hom_epic.pull_sup, h.raw.exact.sub_sup]
  inf := by
    unfold cert internalCut amp literalCut
    intro v U V hu hv
    rw [(tLeft_exact _).sub_inf,(cross _ _ _).hom_monic.push_inf,h.loc'.sub_inf,
      (c.bridge.app v).hom_monic.push_inf,hu,hv,Mor.pull_inf, h.raw.exact.sub_inf]
  bot := by
    unfold cert internalCut amp literalCut
    intro v
    rw [AF.sub_bot, Mor.push_bot,AF.sub_bot,Mor.push_bot,
      Mor.pull_bot, (tAssoc _ _ _).hom_monic.ker, AF.sub_bot]
  top := by
    unfold cert internalCut amp literalCut
    intro v
    rw [AF.sub_top,Mor.push_top,(cross _ _ _).hom_epic.range,
      AF.sub_top,Mor.push_top,(c.bridge.app v).hom_epic.range,Mor.pull_top,AF.sub_top]

  of_sameSb := by
    intro v U V hu same
    have lift {D : Ac.{0}} [Abel D] {F : AF S D} (k : σ.ℓ.Detects F) :
        F.sub ((tLeft p.bat).sub V) = F.sub ((tLeft p.bat).sub U) := by
      have k' : σ.ℓ.Detects ((tLeft p.bat).seq F) :=
        ⟨(tLeft_exact _).seq k.exact, fun X =>
          (k.null (p.bat ⊗ₒ X)).trans (by rw [σ.len X h.battery])⟩
      simpa only [(tLeft_exact _).seq_sub] using ((k'.sub_inj _ _).mpr same).symm
    simp only [cert, internalCut, amp, literalCut,
      h.seed.exact.seq_sub, h.seed.exact.sub_push, h.raw.exact.sub_pull] at hu ⊢
    rw [lift h.seed.detector, lift h.raw, hu]

end Live
end Cable
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
