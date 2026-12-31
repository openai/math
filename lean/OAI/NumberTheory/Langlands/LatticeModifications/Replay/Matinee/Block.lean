module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Tickets
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Spin.TicketsTilt
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.ChromeHarvest
import OAI.NumberTheory.Langlands.MassBasic

/-! # Refusing all sufficiently late requests -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open CategoryTheory.Langlands

open Recording Fock Obstruction Filter
open scoped Ac

variable {R : Route} {s : Show R} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
  {T : (R.X 0).Act} {g : Prism R T} {t : ℕ} {gain ε : ℝ}

private lemma code (g : Prism R T) : IsCode g.code :=
  ⟨g.x.signs.const _, fun _ a _ b => g.x.signs.add a b, fun _ _ => g.x.signs.sep⟩

private lemma mean (k : g.Glint s t gain ε) (pos : 0 < R.reed.r (R.H T)) :
    |R.reed.deg (R.H T) / R.reed.r (R.H T)| ≤ 16 :=
  abs_le.mpr ⟨(le_div_iff₀ pos).mpr (R.reed.ok.hi_deg (h_hi _ _ k.hiT)),
    (div_le_iff₀ pos).mpr (R.reed.ok.lo_deg (h_lo _ _ k.loT))⟩

lemma rank_mass (T : (R.X 0).Act) : R.reed.r (R.H T) ≤ (R.Q 0).mass T :=
  (R.reed.ok.rank_le _).trans ((R.Q 0).mass_piece_le ..)

private lemma frame_size (k : g.Glint s t gain ε) (sm : Small ε) :
    R.reed.r g.frame.X ≤ 5 :=
  (rank_mass g.X).trans (k.hot.mass.trans (by linarith only [sm.2]))

private lemma rank (sig : Signals s) (sm : Small ε) (k : g.Glint s t gain ε) :
    gain - 5001*ε ≤ 49 * R.reed.r (R.H T) + 2*(5000*ε) := by
  classical
  let : LinearOrder g.x.J := linearOrderOfSTO WellOrderingRel
  obtain ⟨_,f⟩ := k.fruit sig sm
  obtain ⟨_,torch,v,_⟩ := f _ le_rfl
  exact torch.rank v (fun _ => Prism.Glint.reads sig ..)

variable [HasDeskWidth]
  {C M D : Ac.{0}} [Abel C] [Abel M] [Tensor C] [TensorExact C] {A : Auditorium C M}
  [Abel D] [Tensor D] [Measured D] [TensorMeasured D] [LengthComplete D] [QLinear D] [Flex D]

lemma block (ward : Ward) (upper : WidthBound) (sig : Signals s)
    (spin : Spin h) (d : Duet P.duo A)
    {c : ℝ} (hc : 0 < c) (hg : 0 < gain)
    (vertices : ∀ᶠ t in atTop, Vertices P h (s.read t 0) (s.n t) c)
    {f : TFun C D} (ex : f.Exact) (lenEq : ∀ X, len D (f X) = A.r X)
    {H : ℝ} (hh : 0 < H)
    (seed : ∀ᶠ b in atTop, Stock f.toAF b H) :
    ∃ ε : ℝ, Small ε ∧ ∀ Z : ℝ, ∃ (m : ℕ) (η ρ : ℝ), 0 < η ∧ 0 < ρ ∧ ∀ N,
      ∀ᶠ t in atTop, ∀ T (g : Prism R T), g.Glint s t gain ε → R.reed.r (R.H T) ≤ Z →
        (ρ ≤ R.reed.r (R.H T) →
          ∀ (J : Type) (_ : Fintype J) (u : (J → Bool) → h.Index),
            ∃ p : (spin.facet d u).Pair (R.H T),
              Access f p g.frame g.code m η N (bits (s.n t))) →
        False := by
  have cp : 0 < 2*c := by positivity
  obtain ⟨b₀,se⟩ := eventually_atTop.mp seed
  obtain ⟨ε,sm,save⟩ := rates hh cp hg
  refine ⟨ε,sm,fun Z => ?_⟩
  obtain ⟨y,M',ρ,hy,hm,r⟩ := save Z
  obtain ⟨m,η,e,h⟩ := ward M' y hm hy
  refine ⟨m,η,ρ,e,r.floor_pos,fun N => ?_⟩
  obtain ⟨w,hw,order⟩ := h N
  filter_upwards [vertices,sig.tends.eventually (r.fits w b₀ hw)] with t v fits
  intro T g k hi acc
  have lo := r.floor (rank sig sm k)
  have pos := r.floor_pos.trans_le lo
  obtain ⟨o,pol⟩ := order k.valid (code g) (g.x.signs.const _) pos
    ((frame_size k sm).trans (r.limit lo))
  obtain ⟨J,_,u,tilts⟩ := spin.vertices d hc v
  obtain ⟨p,hp⟩ := acc lo J inferInstance u
  obtain ⟨a,fruit⟩ := k.fruit sig sm
  obtain ⟨q,b,_,_,hb,fit⟩ := fits (Fintype.card J) _ lo hi
  exact fruit_obstruction upper ex lenEq (se b hb) pol fruit
    (fun _ X => sig.unit _ _ _ _) pos (mean k pos) hp cp hy (fun l => tilts (a l)) fit

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
