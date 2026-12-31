module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Delivery
public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.AG.Strong
import OAI.NumberTheory.Langlands.AG.Duality
public import OAI.NumberTheory.Langlands.AG.Pullback

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k]
  {X Y Z U V : Space k}

variable {H B : Space k}

omit [ChartChow k] in
private lemma dry [Good H] [Good U] [Good B] [Good (pt k)]
    {s : B ⟶ U} {l : B ⟶ H} {i : H ⟶ B} {j : U ⟶ B}
    {x : pt k ⟶ U} {o : pt k ⟶ H}
    (r : IsPullback (toPt H) i x s) (t : IsPullback (toPt U) j o l)
    (i₁ : i ≫ l = 𝟙 H) (j₁ : j ≫ s = 𝟙 U) (meet : IsPullback x o j i)
    (δ : Op o) (ξ : Op x) (z : CH B) :
    δ.eval ((ξ.base r).eval z) = ξ.eval (δ.act t z) := by
  have h := Op.exchange (δ.base t) (ξ.base r) meet z
  rw [Op.base_act,Op.base_act ξ,Op.base_eval δ] at h
  simp only [i₁,j₁, show o ≫ toPt H = 𝟙 _ from Subsingleton.elim ..,
    show x ≫ toPt U = 𝟙 _ from Subsingleton.elim ..] at h
  exact h

variable [ChartDimAPI k] [ECyAPI k] {n m : ℤ}

private lemma splitDry [Good U] [Good B]
    (hx : Charted X) (hy : Charted Y)
    {a : Y ⟶ X} {j : X ⟶ Y} (ar : PQPRep a) (jr : PQPRep j)
    (e : j ≫ a = 𝟙 _)
    (xd : DimLE X n) (yd : DimLE Y m)
    {α : Op a} (hd : α.HasDegree (n-m)) {δ : Op j}
    (dd : δ.HasDegree (m-n)) (he : α.thenAs δ e = Op.unit X)
    (c : ECy X n)
    {u : U ⟶ X} {b : B ⟶ Y} {t : U ⟶ B} (hu : PQPChart u) (hb : PQPChart b)
    (s : IsPullback u t j b) :
    δ.act s (ECy.eval b (ECy.cap α m c)) = ECy.eval u c := by
  have rep : PQPRep (𝟙 X) := e ▸ jr.comp ar
  have deg : (Op.unit X).HasDegree (n-n) := sub_self n ▸ Op.unit_degree X
  rw [← ECy.eval_cap hy hx jr xd dd hb s, ← ECy.cap_thenAs hx hy hx ar jr yd xd hd dd e,
    he,ECy.eval_cap hx hx rep xd deg hu (.id_vert _),Op.unit_act]

private abbrev zero (o : pt k ⟶ H) (X) : X ⟶ prod X H :=
  prod.lift (𝟙 X) (toPt X ≫ o)
private abbrev run (x : pt k ⟶ X) (H) : H ⟶ prod X H :=
  prod.lift (toPt H ≫ x) (𝟙 H)

omit [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ECyAPI k] in section

private lemma zero_pb (o : pt k ⟶ H) (X) :
    IsPullback (toPt X) (zero o X) o prod.snd := by
  refine .of_bot ?_ (by simp [zero]) ((prod.isPullback ..).flip)
  rw [show o ≫ toPt H = 𝟙 _ from Subsingleton.elim ..,
    show zero o X ≫ prod.fst = 𝟙 _ by simp [zero]]
  exact .id_vert _

private lemma run_pb (x : pt k ⟶ X) (H) :
    IsPullback (toPt H) (run x H) x prod.fst := by
  refine .of_bot ?_ (by simp [run]) (prod.isPullback ..)
  rw [show x ≫ toPt X = 𝟙 _ from Subsingleton.elim ..,
    show run x H ≫ prod.snd = 𝟙 _ by simp [run]]
  exact .id_vert _

private lemma meet_pb (x : pt k ⟶ X) (o : pt k ⟶ H) :
    IsPullback x o (zero o X) (run x H) := by
  refine .of_right ?_ ?_ (zero_pb o X)
  · rw [show run x H ≫ prod.snd = 𝟙 _ by simp [run],
      show x ≫ toPt X = 𝟙 _ from Subsingleton.elim ..]
    exact .id_horiz _
  · apply (prod.isPullback ..).hom_ext
    · simp [zero,run]; rw [← Category.assoc, show o ≫ toPt H = 𝟙 _ from Subsingleton.elim .., Category.id_comp]
    · simp [zero,run]; rw [← Category.assoc, show x ≫ toPt X = 𝟙 _ from Subsingleton.elim .., Category.id_comp]

private abbrev hatch (u : U ⟶ X) (H) : prod U H ⟶ prod X H :=
  prod.lift (prod.fst ≫ u) prod.snd

private lemma hatch_pb (u : U ⟶ X) (H) :
    IsPullback (hatch u H) prod.fst prod.fst u := by
  refine .of_right ?_ (by simp [hatch]) (prod.isPullback ..).flip
  rw [show u ≫ toPt X = toPt U from Subsingleton.elim ..,
    show hatch u H ≫ prod.snd = prod.snd by simp [hatch]]
  exact (prod.isPullback ..).flip

private lemma passage (u : U ⟶ X) (o : pt k ⟶ H) :
    IsPullback u (zero o U) (zero o X) (hatch u H) := by
  refine .of_right ?_ ?_ (zero_pb o X)
  · rw [show hatch u H ≫ prod.snd = prod.snd by simp [hatch],
      show u ≫ toPt X = toPt U from Subsingleton.elim ..]
    exact zero_pb ..
  apply (prod.isPullback ..).hom_ext
  · simp [zero,hatch]; rw [← Category.assoc]; simp
  · simp [zero,hatch]; rw [← Category.assoc, show u ≫ toPt X = toPt U from Subsingleton.elim ..]
end

variable [Good (pt k)] [Good H]

/-- A bivariant relating the chart classes across an action. -/
public lemma dryer
    (px : PerfectQP (pt k)) (hx : Charted X) (hh : PerfectQP H)
    {a : prod X H ⟶ X} (ha : IsPullback prod.snd a (toPt _) (toPt _))
    (o : pt k ⟶ H) (e : prod.lift (𝟙 X) (toPt X ≫ o) ≫ a = 𝟙 X)
    (xd : DimLE X n) (yd : DimLE (prod X H) m)
    {θ : Op (toPt H)} (strong : θ.Strong (n-m)) (surj : Function.Surjective θ.eval)
    (c : ECy X n)
    [Good U] {u : U ⟶ X} (hu : PQPChart u)
    {x : pt k ⟶ U} (ξ : Op x)
    {i : V ⟶ H} (hi : PQPChart i)
    {g : V ⟶ U}
    (hg : i ≫ prod.lift (toPt H ≫ x ≫ u) (𝟙 H) ≫ a = g ≫ u) :
    ∃ γ : Op g, γ.eval (ECy.eval u c) =
      etPull i (θ.eval (ξ.eval (ECy.eval u c))) := by
  have rep := hh.rep px.charted (toPt H)
  have ar := rep.base ha
  have hd := strong.degree.base ha
  have hp := hx.prod hh.charted
  have hb := hu.base (rep.base (prod.isPullback ..).flip) (hatch_pb u H)
  have := hb.good

  have oe : o ≫ toPt H = 𝟙 _ := Subsingleton.elim ..
  obtain ⟨δ,dd,de⟩ := strong.section_split (.id_horiz _) oe
  rw [Op.base_id] at de
  have md : (δ.base (zero_pb o X)).HasDegree (m-n) := by simpa using dd.base (zero_pb o X)
  have me : (θ.base ha).thenAs (δ.base (zero_pb o X)) e = Op.unit X := by
    rw [← θ.thenAs_base δ (e := oe) (.of_good _) (.of_good _) ha (zero_pb o X) e
      (.id_vert _), de, Op.unit_base]
  have zr := (px.rep hh.charted o).base (zero_pb o X)
  let y := ECy.cap (θ.base ha) m c
  let z := ECy.eval (hatch u H) y
  have cut : δ.act (zero_pb o U) z = ECy.eval u c := by
    have h := splitDry hx hp ar zr e xd yd hd md me c hu hb (passage u o)
    rw [Op.base_act] at h
    simp only [show hatch u H ≫ prod.snd = prod.snd by simp [hatch],
      show u ≫ toPt X = toPt U from Subsingleton.elim ..] at h
    exact h
  have dv : θ.eval (ξ.eval (ECy.eval u c)) = (ξ.base (run_pb x H)).eval z := by
    rw [← cut,← dry (run_pb x H) (zero_pb o U) (by simp [run]) (by simp [zero]) (meet_pb x o)]
    obtain ⟨v,hv⟩ := surj ((ξ.base (run_pb x H)).eval z)
    rw [← hv, ← θ.thenAs_eval δ oe (.of_good _),de,Op.unit_eval]

  rw [dv]
  apply delivery hx ar (ECy.cap_graph hx hp ar yd hd c) hb hh _ hi hu
  rw [← hg, ← Category.assoc (run x H)]
  have e₁ : run x H ≫ hatch u H = prod.lift (toPt H ≫ x ≫ u) (𝟙 H) := by
    apply (prod.isPullback ..).hom_ext
    · simp [run,hatch]; rw [← Category.assoc]; simp
    · simp [run,hatch]
  rw [e₁]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
