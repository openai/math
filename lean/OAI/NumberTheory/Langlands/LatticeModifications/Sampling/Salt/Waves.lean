module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Pour
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Gauge

section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

@[expose] public def Contact (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [ChartChow k] :
    Prop :=
  ∀ {A B X Y : Space k} {f : X ⟶ A} {g : Y ⟶ B} {p : B ⟶ A} {j : Y ⟶ X}
    (sq : IsPullback g j p f) {T : Cup.Tether p} {m n l : ℤ},
    m - n = l → Cup.Tether.Room p l → T.Valid l →
    Charted X → Charted Y → DimLE X m → DimLE Y n →
    ∀ (y : Y.Pt), HasDim y n → ∀ (z z' : ECy X m),
    (HasDim (ptMap j y) m → ECy.coeff (ptMap j y) z = ECy.coeff (ptMap j y) z') →
    ECy.coeff y (T.app sq n z) = ECy.coeff y (T.app sq n z')

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [ECyAPI R.k] [MiniEtaleAPI R.k]
  [Brooke.Sound R] [Brooke.Gauge R] [MeadowQP R.toGround] [FlatAPI R.k] [Slick R.k]
  [AngleLaw R] [RiseAPI R]

lemma floe_wet [S.BedAPI] (ct : Contact R.k)
    {P : Layer S} [NeZero P.level] [Finite σ]
    {C : Coast D O σ d} {C' : Coast D P σ d}
    (h : Spring C) (h' : Spring C') (u : Floe C' C)
    {ω ν} (t : Scoop C ω ν) (t' : Scoop C' ω ν) :
    t'.z = (u.p.spTether (S.forgetOp u.p.le)).app u.square _ t.z := by
  obtain ⟨θ,f,wet⟩ := t.wet
  obtain ⟨θ',f',-⟩ := t'.wet
  refine h'.wet.unique t'.wet ⟨θ',f',?_⟩
  intro x hx dx
  have loc : ptMap u.k x ∈ C.s.set := by
    obtain ⟨v,rfl⟩ := C'.s.range.symm.subset hx
    rw [← ptMap_comp,u.pixel.w,ptMap_comp]
    exact C.s.mem _
  have rise := u.p.rises C.valid.layer C'.valid.layer (NeZero.pos _)
  have hs := rise.valid (S.forgetOp_degree _)
  have eq := (hs.rule u.sp u.pixel h.firm.sp h'.firm.sp h.stage.charted h'.stage.charted).push
    h.small h'.small h.dim h'.dim (by omega)
    (Cup.stage_red h.firm.sp (special_airy h.firm.sp) C.s.closed C.s.stable).proper t.z
  rw [← eq, ← u.pour h h' f f']
  exact ct u.sp (by omega) rise.room hs h.firm.sp h'.firm.sp h.small h'.small x dx _ _ (wet _ loc)

variable [S.BedAPI] [S.Canvas] [S.ChangeLaw] [Ground.Basis R.toGround] [ChowPointAPI R.k]
  [LocalDegreeAPI R.k] [S.CanopyAPI] [Cup.API R.k] [CycleAPI R.k] [EulerAPI R.k]
  [CarrierAPI R.k] [R.Valid] [BrineAPI S]

public lemma waves_core (ct : Contact R.k)
    (base : ∀ {O : Layer S} [NeZero O.level] {σ : Type} [Finite σ] {d}
      (C : Coast D O σ d), Spring C ∧ Isles C ∧
        ∀ {H : Hasse C.s d} (k : Ledger H C.r),
        Audit k ∧ (C.Y.Selects C.s → StillCenter C.s → Bill.Lights k.proper))
    (ω : Brine D) : ∃ ν, Waves S ω ν := by
  obtain ⟨ν,ex,h⟩ := BrineAPI.rates (S := S) ω
  refine ⟨ν,ex,?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ _ C
    exact ⟨(base C).1.scoop _ (h C.valid.layer _), fun ⟨t⟩ => t.good (base C).1⟩
  · intro _ _ _ _ _ C t
    exact readable (base C).1 t ex (t.good (base C).1) (base C).2.1
  · intro _ _ _ _ _ C t H k
    have r := readable (base C).1 t ex (t.good (base C).1) (base C).2.1
    exact ledger (base C).1 t ex r ((base C).2.2 k).1
  · intro _ _ _ _ _ _ _ C C' u
    have l := (base C).1
    have l' := (base C').1
    exact ⟨u.mild l l',fun t t' => tilt_area t t' l u (floe_wet ct l l' u t t')⟩
  · intro _ _ _ _ _ C sel still H pat k
    obtain ⟨a,l⟩ := (base C).2.2 k
    exact detect a pat (radiant (base C).1.firm.sp a (l sel still))

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
