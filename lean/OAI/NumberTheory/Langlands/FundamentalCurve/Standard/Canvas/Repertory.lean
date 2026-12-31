module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Whole
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Setting

/-!
# The simultaneous representatives proposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape Shadow Via Forms Global

variable {k : Type} [Field k] [Points k]
  {C : Canvas k} [HaveOmega k] [RatPSD.StepAction] [Points.HeightAPI k]
  (Z : C.Zones) (U : C.Scorebook) (a : C.Amplifies)
  [C.high.HasSt C.d]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (g : C.G.Z → H →L[ℂ] H) (e : C.Height ≃ₗᵢ[ℂ] H)

/-- Representatives statement in any prescribed frame of the lab.
A common word containing the reference and any requested rows (e.g. gates).
Reading by placement to the middle, unary gauge and stable projection,
in the canonical identification with the height. -/
def Repertory [∀ i, (Z.desk U i).Working] (B : C.Baton) : Prop :=
  ∀ (b : C.Baton), b.lab = B.lab →
    ∀ (S : Cof) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : C.Role (right S) ι)
      (s : Finset C.pool.I) (Y : Set (Tones g (Theatre.costar ρ))), Y.Countable →
        ∃ w : Finset C.pool.I, s ⊆ w ∧ (b.anchor S).i ∈ w ∧
          ∀ y ∈ Y, ∃ T : Col ι (Z.desk U (right S)).P,
            (∀ j, (Z.desk U (right S)).OnWord w (T j)) ∧
            ‖T‖ = ‖y‖ ∧
            ∀ p, tracks e ((tune Z U a).extract b ρ p T) = y.val

theorem repertory [C.D.sc.HasStPull] [Pinching k] [Recovery]
    (hw : Desk.HoldsWords k)
    {B : C.Baton} (h : Z.Placed U)
    (dense : LeftDense C) (l : Listens Z B.lab)
    (conj : ∀ z x, e (C.D.sc.stPull z x) = g z (e x)) :
    ∃ _ : ∀ i, (Z.desk U i).Working, Repertory Z U a g e B := by
  classical
  have := lights Z U h
  refine ⟨this, fun b hb S ι _ _ ρ s Y hc => ?_⟩
  have := hc.to_subtype
  have act := active Z U a h
  have snd := sounded Z U a h dense
  have l' : Listens Z b.lab := hb ▸ l
  have r : (tune Z U a).Performance b :=
    ⟨act,snd,supply Z U a h,(hears U a b h l').repertoire act snd⟩
  let τ := rotateTones _ conj (Theatre.costar ρ)
  let d := (b.anchor S).i
  let X := Z.desk U (right S)
  have rep (y : Tones g (Theatre.costar ρ)) :
      ∃ T : Col ι X.P,
        (‖T‖ = ‖y‖ ∧ ∀ p, tracks e ((tune Z U a).extract b ρ p T) = y.val) ∧
        ∀ j, X.Held (insert d s) (T j) := by
    obtain ⟨x,rfl⟩ := τ.surjective y
    obtain ⟨T,n,eq,m,f⟩ := r.represents_held ρ x
    have z : ‖tracks e x.val‖ = ‖x‖ := norm_lines _ _ fun _ => e.norm_map _
    exact ⟨T, ⟨n.trans z.symm,fun p => congrArg (tracks e) (eq p)⟩, fun j =>
      ⟨m j, fun i hi => f i (hi d (Finset.mem_insert_self ..)) j⟩⟩
  choose T out held using rep
  obtain ⟨w,sub,on⟩ := hw X (h.equipped _) (fun i : Y × ι => T i.1 i.2)
    (fun _ => held _ _)
  exact ⟨w, (Finset.subset_insert ..).trans sub, sub (Finset.mem_insert_self ..),
    fun y hy => ⟨_, fun j => on (⟨y,hy⟩,j), out y⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
