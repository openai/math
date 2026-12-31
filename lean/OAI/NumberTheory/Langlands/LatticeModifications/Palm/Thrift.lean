module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantMaker

/-!
# Creator pricing law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open _root_.CategoryTheory DG Lab Wall XP AG AG.Space _root_.Filter

/-- The two-formula case: the same widths and principal aperture
finance the complementary costs at every depth because the script
has the prescribed reading both on the paid leg and its complement.
Thus one fixed budget suffices.
-/
class ThriftLaw : Prop where
  cheap {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {A : Ordnance S} {d : Dial S σ}
    {m : Brocade S} {c : m.Seal A.D} {U : Set A.D.Stone}
    {reg : Regalia S.Panel} {u : S.Panel → σ → ℝ} {deg : ℕ} :
    (∀ n, m.Trade A c n) → A.Armed → d.Valid → reg.Homog deg →
    Thrifty (fares A d m c U) reg u

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {d : Dial S σ}

lemma rig_dense (ar : A.Armed) : NeBot (atTop : Filter A.Rig) :=
  letI : Nonempty A.Rig := ⟨(ar.upper_many (ι := Empty) Empty.elim).choose⟩
  letI : IsDirectedOrder A.Rig := ⟨ar.upper⟩
  inferInstance

variable [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
  [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
  {B : Scene (orthant σ)} {M : Lab (Option σ)}
  {mode : Seal.Mode} {p : (A.alcove d).Bounty (B.sec mode)}
  {X : BP.Gadget B M} {T : Tariff}
  {m : Brocade S} {c : m.Seal A.D} {U : Set A.D.Stone}
  {reg : Regalia S.Panel} {u : S.Panel → σ → ℝ}
  {i : R.I} {j deg : ℕ}
  {made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word}

/-- XP credit at coined weight. -/
theorem Grant.price_credit [ThriftLaw] (g : Grant mode p X T (fares A d m c U))
    (tr : ∀ n, m.Trade A c n)
    (ar : A.Armed) (dv : d.Valid)
    (h : m.Makes A d c j reg i made)
    (hom : reg.Homog deg)
    (lift : d.Lifts u) (coin : A.D.Coin U)
    (hs : A.D.plaques.diagram ⁻¹' U ∈ A.D.plaques.small) :
    ∃ k, BP.Credit mode (railPath σ) X
      (some (reg.correction (fun i => duo (u i) 0) (duo 0 (-1)))) k
      (fun Z => p.price i j made Z (A.D.plaques.chip hs)) := by
  have := rig_dense ar
  exact g.maker h (ThriftLaw.cheap tr ar dv hom) lift coin hs

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
