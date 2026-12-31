module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Clan

/-! # Resolution on horizontal arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

abbrev join : P.H.grove.graph.Map P.bill.seeds := ⟨P.key,P.horizon⟩

private theorem key_surj (x : P.bill.seeds.Obj) : ∃ i, P.key i = x := by
  rcases x with ⟨i,t⟩
  obtain rfl : (0 : Idle) = t := Subsingleton.elim _ _
  exact ⟨i,rfl⟩

variable [CanvasLaw] {P} {b}

theorem join_witness (g : P.H.Coherent) (v : P.bill.studio.Valid P.F.cone b)
    (m : Seal.Mode) : (P.A.gen m).Resolves P.join := by
  have k (x : P.bill.seeds.Obj) : P.join.obj x.1 = x := by
    obtain ⟨_,rfl⟩ := P.key_surj x
    rfl
  refine (P.A.gen m).resolves_of P.join Prod.fst
    (fun x => eqToIso (congrArg _ (k x))) ?_ (fun _ => .id _) ?_
  · intro x
    obtain ⟨_,rfl⟩ := P.key_surj x
    exact .id _

  · intro i j a
    obtain ⟨i,rfl⟩ := P.key_surj i; obtain ⟨j,rfl⟩ := P.key_surj j
    let X := (P.A.gen m).pre P.join
    change X.Span (i := i) (j := j) (𝟙 _ ≫ (P.A.gen m).map a ≫ 𝟙 _)
    let u : P.Old i j := ⟨_,legal g a⟩
    have eq : (P.A.gen m).map a = X.map u := by
      obtain ⟨_,d⟩ := v.scan m
      exact d.eq ((d.live _).mp ((d.live _).mono fun _ y x =>
        ⟨_,d.stroke a x y,d.stroke (P.horizon u) x y⟩))
    rw [Category.comp_id,Category.id_comp,eq]
    exact .edge _

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
