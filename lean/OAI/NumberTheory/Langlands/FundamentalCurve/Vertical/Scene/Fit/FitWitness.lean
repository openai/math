module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.FitMaps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.Firm

/-!
# Firm maps and realizing independence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J}
    {L M : T.Level} {a b : Mode} {S : Scene x L a} {U : Scene y M b}
    (m : Move T x y)

variable [B.Valid] [T.Valid] [ActiveAPI] [Spectrum T] [LineLiftAPI]

namespace Scene

theorem Fit.strong (h : S.Fit) (k : U.Fit)
    (hl : L ≤ M) (ha : a ≤ b) (hm : m.factor = 1) :
    ∃ f : BasedMap S.F U.F, S.Tracks U hl ha m f.toBasedTMap ∧ f.CutExact ∧ f.Strong := by
  obtain ⟨f,hf⟩ := h.tracks m k hl ha
  let g : BasedMap S.F U.F :=
    { f with rank_eq := hf.rank, deg_eq := fun X => by rw [hf.deg,hm,one_mul] }
  exact ⟨g,hf,h.firm m k hm g hf⟩

theorem Fit.witness (h : S.Fit)
    {e : T.Active x} [e.Valid] (d : e.Diagonal) [d.Good] :
    ∃ f, S.Witness d f := by
  obtain ⟨f,cut,line,deg,rank⟩ := h.lift .id d e.F (e.emb.comp S.emb)
    (witnessLine d ∘ Move.id.pat ∘ Label.pat) (fun _ p => by rw [Move.emb_id]; rfl)
  have hm : (Move.id (T := T) (x := x)).factor = 1 := scale_one
  let g : BasedMap S.F e.F :=
    { f with rank_eq := rank, deg_eq := fun X => by rw [deg,hm,one_mul] }
  have hc := h.cutExact .id g hm (fun p => by rw [Move.emb_id]; exact cut p)
  simp only [Function.comp_apply,Move.pat_id] at line
  have := h.coherent
  have : e.R.Coherent := e.regular.coherent
  exact ⟨g,Vertical.lit h.shows h.generates d g hc cut line,line⟩

end Scene

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
