module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge.Convention
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Firebox
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire

/-!
# From a trait model over incidence base to a Rig over the bonfire

Combines algebraization, map descent (over incidence blowup),
and literal raising. The choice of level is left late in the day,
e.g. after all bonfire thresholds are known.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {D : Backdrop S} {U : Space R.k} {O : Layer S}

/-- Over the incidence base at specified orders, independent of precision. -/
def Incidence (y : U ⟶ O.space) (r : S.Rattle) (u : R.I → ℕ) : Prop :=
  ∃ f : O.Map (Layer.plain S 1), f.e = 1 ∧
  ∃ (Z : Space R.k) (π : Z ⟶ (Layer.plain S 1).space), IsBlowup (r.firebox u) π ∧
    ∃ i, i ≫ π = y ≫ f.map

lemma Incidence.toBlowup {y : U ⟶ O.space} {r : S.Rattle} {u : R.I → ℕ}
    (h : Incidence y r u)
    {Z : Space R.k} {π : Z ⟶ (Layer.plain S 1).space} (bp : IsBlowup (r.firebox u) π) :
    ∃ f : O.Map (Layer.plain S 1), f.e = 1 ∧ ∃ i, i ≫ π = y ≫ f.map := by
  obtain ⟨f,e,_,_,b,i,hi⟩ := h
  exact ⟨f,e,i ≫ (b.iso bp).hom, by rw [Category.assoc,IsBlowup.iso_hom_comp,hi]⟩

/-- The rig is a literal raise, both layer and model pulled back. -/
def Raised {A : Ordnance S} (X : A.Rig) (d : Reading A.D O) (M : Model O A.T) : Prop :=
  ∃ a : X.M.Map M, a.layer.e = 1 ∧ a.layer.Reads X.r d ∧
    IsPullback a.layer.map X.O.base O.base (S.forget a.layer.le) ∧
    IsPullback a.map X.M.map M.map a.layer.map ∧
    X.M.act.Equivariant M.act a.map

/-- Parking as a Rig, even at a crossing. -/
def Ready (y : U ⟶ O.space) (A : Ordnance S) (M : Model O A.T) : Prop :=
  ∀ (d : Reading A.D O) (l : ℕ), O.level ≤ l → A.floor ≤ l →
    ∃ X : A.Rig, X.O.level = l ∧ Raised X d M ∧
      ∀ (r : S.Rattle) (o : r.Spark A) (b : r.Bonfire o),
        (Nonempty r.Hot → Incidence y r o.order) → b.min ≤ l → b.f.toHeat.On X.cell

/-- For a trait model, at any matching sufficiently deep spelling:
a comparison model with the crossing property. -/
def Blaze : Prop :=
  ∀ {R : Roster} {S : Shape R} (b : TraitPoint S), b.Admissible →
    ∀ {O : Layer S}, O.Valid → 0 < O.level →
      ∀ Y : Relative O b.backdrop, Y.Projective → NormalP Y.space →
        ∃ n, ∀ A : Ordnance S, Crewed.Deep A.N n → (∃ e, Matches b.backdrop A.T A.N e) →
          ∃ (M : Model O A.T) (c : Comparison Y M), M.Cylinder ∧ M.Loose A.N ∧ c.Good A.N ∧
            NormalP M.space ∧ Ready Y.over A M

/-- For a polynomial model at any loose precision: the crossing property. -/
def PolyBlaze : Prop :=
  ∀ {R : Roster} {S : Shape R} (A : Ordnance S) {O : Layer S}, 0 < O.level →
    ∀ M : Model O A.T, M.Cylinder → M.Loose A.N → NormalP M.space →
      Ready M.map A M

section

variable {A : Ordnance S} {M : Model O A.T} {Y : Relative O D} {c : Comparison Y M}

lemma polyBlaze_of_admission (adm : Model.Admission) (auto : Model.AutoMap)
    (lit : Model.Literal) : PolyBlaze := by
  intro R S A O pos M m loose normal d l ol fl
  obtain ⟨P,s,f,pl,p,u,v,w,k⟩ := lit d m.layer pos l ol
  obtain ⟨L,a,rfl,pb,eqv,cyl,normal',loose'⟩ := k M m
  let X : A.Rig := ⟨P,s,L,((adm L cyl).2.2 (normal' normal)).1,
    loose' loose, pl.symm ▸ fl⟩
  refine ⟨X,pl,⟨a,u,v,w,pb,eqv⟩,?_⟩
  intro r o b over bl
  have bp : IsBlowup (r.firebox o.order) b.M.map := b.blowup
  have bv : b.M.Valid := b.sound.polarized.toValid
  have inc : Incidence M.map r o.order := by
    cases isEmpty_or_nonempty r.Hot with
    | inl e =>
      let a := O.forgetPlain pos
      refine ⟨a,rfl,_,𝟙 _,?_,_,Category.comp_id _⟩
      have hi : r.firebox o.order = ⊤ := by
        simp [Shape.Rattle.firebox,QIdeal.one_eq_top]
      rw [hi]
      exact IsBlowup.id bp.target QIdeal.fg_top QIdeal.principal_top (by simp)
    | inr h => exact over h
  obtain ⟨g,t,z,hz⟩ := inc.toBlowup bp
  obtain ⟨j,rfl,-,eqj⟩ := auto g t bv (adm M m).1 z hz
  exact ⟨pl.symm ▸ bl, a.trans j, by change a.layer.e * j.layer.e = 1; rw [t,u,mul_one],
    eqv.trans eqj⟩

lemma ready_of_good (poly : PolyBlaze) (pos : 0 < O.level) (m : M.Cylinder)
    (loose : M.Loose A.N) (hc : c.Good A.N) (normal : NormalP M.space) :
    Ready Y.over A M := by
  intro d l ol fl
  obtain ⟨X,p,q,k⟩ := poly A pos M m loose normal d l ol fl
  refine ⟨X,p,q, fun r o b inc => k r o b (fun ne => ?_)⟩
  have bp : IsBlowup (r.firebox o.order) b.M.map := b.blowup
  obtain ⟨g,t,y,hy⟩ := (inc ne).toBlowup bp
  obtain ⟨z,-,hz⟩ := hc.desc g t b.M b.sound.polarized.toValid y hy
  exact ⟨g,t,_,_,bp,z,hz⟩

theorem blaze_of_algebraization (poly : PolyBlaze) (alg : Algebraization) : Blaze := by
  intro R S b hb O ho pos Y hy hn
  obtain ⟨n,h⟩ := alg b hb ho Y hy
  refine ⟨n,fun A d t => ?_⟩
  obtain ⟨M,c,m,l,hc,n⟩ := h A.T A.N d t
  exact ⟨M,c,m,l,hc,n hn,ready_of_good poly pos m l hc (n hn)⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.TraitBridge
