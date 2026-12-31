module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eye
public import OAI.NumberTheory.Langlands.LatticeModifications.Compose
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.GaugeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.StampKey

/-!
# Mapping a family of tiles based at the standard lattice into the marked branch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slice

open _root_.CategoryTheory AG AG.Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (c : Mosaic w) {a : ℕ}
  {σ : E ≃ E} [Finite E]
  {t l : ℕ} (r : MarkRange w a t l) (ζ : Postmark p k n σ a)
  {X : Space k} (f : X ⟶ c.tile p k)

abbrev home (X : Space k) : X ⟶ latSpace p k n E := toPt X ≫ latSpace.stdHom ..

structure Rut where
  slot : X ⟶ c.sector r ζ
  polar : slot ≫ c.look r ζ ≫ c.iris .. = f

namespace Rut

variable {c r ζ f} (u : Rut c r ζ f)

def sheet : X ⟶ piece p k σ w a t l := u.slot ≫ c.glance ..

abbrev port := u.sheet ≫ pieceProject ..

abbrev token := u.sheet ≫ pb.fst .. ≫ key ..

abbrev output := u.sheet ≫ pb.snd .. ≫ bounded.ι .. ≫ marked.forget ..

/-- Based, with an exact witness from the global j (in coordinates). -/
structure Based (j : J p k n σ) : Prop where
  frame : u.port ≫ returnLeg.base .. = home X
  clutch : u.port ≫ returnLeg.clutch .. = home X ≫ isoJet.refl ..
  address {A : CommAlgCat.{0} k} (x : X A) :
    u.token.app x = isoJet.ofGauge t (latSpace.std p n E A) (J.point A j)⁻¹
  path : u.output = f ≫ c.tileChain .. ≫ chain.translate j w

lemma port_eye :
    u.port = u.slot ≫ c.look r ζ ≫ c.lid .. := by
  rw [port, sheet, Category.assoc, Mosaic.glance_pieceProject]

lemma port_path : u.port ≫ returnLeg.path .. = f ≫ c.tileChain .. := by
  rw [port_eye, Category.assoc, Category.assoc, ← (c.eye_pb ..).w]
  rw [← Category.assoc (c.look ..), ← Category.assoc, polar]

end Rut

lemma rut_exists (hf : f ≫ c.tileBase .. = home X)
    {j : J p k n σ} (tie : ζ.Seal j) :
    ∃ u : Rut c r ζ f, u.Based j := by
  let dome : X ⟶ latSpace p k n E := home X
  let reach := f ≫ c.tileChain ..
  have src : reach ≫ chain.src .. = dome := by
    unfold reach; rw [Category.assoc, Mosaic.tileChain_src, hf]
  have tgt : reach ≫ chain.tgt .. = dome := by
    unfold reach; rw [Category.assoc, Mosaic.tileChain_tgt, hf]
  have fix : dome ≫ latSpace.F p k n 1 σ = dome := hom_ext fun _ _ => latSpace.F_std (σ := σ) ..
  let chainIn : X ⟶ marked p k σ w :=
    (markedSub ..).lift reach (fun x => by
      constructor
      · exact congrArg (·.app x) (show reach ≫ chain.src .. =
          (reach ≫ chain.tgt ..) ≫ latSpace.F p k n 1 σ by rw [src, tgt, fix])
      · rw [show (reach.app x).tgt = _ from congrArg (·.app x) tgt]; exact .refl _)
  let result := chainIn ≫ marked.translate j w
  have end_eq : result ≫ marked.forget .. ≫ chain.tgt .. = dome ≫ latSpace.translate j := by
    rw [← tgt]
    rfl
  have peg_eq : result ≫ marked.forget .. ≫ chain.tgt .. =
      (toPt X ≫ ζ.mark) ≫ marked.forget .. ≫ chain.tgt .. := by
    rw [end_eq, show ζ.mark = _ from tie]
    rfl
  let stage : X ⟶ uAtlas p k σ w l :=
    returnLeg.lift dome reach (dome ≫ isoJet.refl ..) (by rw [fix, src])
      (by rw [Category.assoc, isoJet.refl_src])
      (by rw [Category.assoc, isoJet.refl_tgt, Category.comp_id, tgt])
  let token : X ⟶ isoJet p k n E t := {
    app := fun {A} _ => isoJet.ofGauge t (latSpace.std p n E A) (J.point A j)⁻¹
    naturality := fun φ _ => by
      simp only [isoJet.map_ofGauge, ← map_inv, J.point_map, latSpace.map_std] }
  let route : X ⟶ uBranch p k σ w t l :=
    lift stage result token (fun {A} x => Witness.mem (x := J.point A j) (b := 1) (by
      constructor
      · rw [isoJet.ofGauge_one]; rfl
      · rfl
      · rw [fx_point, mul_one]
      · rw [fx_point]; rfl
      · exact congrArg (·.app x) end_eq))
  have bound : marked.MapsBounded result a := by
    intro A x
    rw [marked.piece_mem, show (result.app x).val.tgt = _ from congrArg (·.app x) peg_eq]
    exact (ζ.peg.app (A := A) ()).property
  let loc : X ⟶ c.eye p k σ l := pb.lift f stage rfl
  let car : X ⟶ piece p k σ w a t l := pb.lift route (bounded.lift bound) rfl
  let go : X ⟶ c.views p k σ a t l := pb.lift car loc rfl
  have peek_eq : toPt X ≫ ζ.peg = go ≫ c.peek p k σ r := by
    rw [← cancel_mono (bounded.ι ..), ← cancel_mono (marked.forget ..),
      ← cancel_mono (chain.src ..), ← chain.tgt_nil]
    change ((toPt X ≫ ζ.peg) ≫ bounded.last ..) ≫ (ball ..).ι =
      ((go ≫ c.peek ..) ≫ bounded.last ..) ≫ (ball ..).ι
    rw [Category.assoc go, Mosaic.peek_last]
    exact peg_eq.symm
  exact ⟨⟨pb.lift (toPt X) go peek_eq,rfl⟩,rfl,rfl,fun _ => rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slice
