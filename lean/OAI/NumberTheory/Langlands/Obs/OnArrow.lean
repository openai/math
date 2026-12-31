module

public import OAI.NumberTheory.Langlands.ObsBasic
public import OAI.NumberTheory.Langlands.TensorPP.PPActive
public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.AF.AFProdSb

/-!
# Transfer of arrows along an observation

An arrow between wires in the source abelian category need not admit
specialization as an arrow -- the specialized graph may be multivalued.
When it does, we get good calculus including composition and transfer of
incidences (despite *not* commuting with images in general).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Obs

open scoped Ac
open bip

universe u

variable {C D E : Ac.{u}} [Abel D] [Measured D] [Abel E] [Measured E]
variable {F : AF C D} {G : AF C E} {X Y Z : C} (o : Obs F.rankPP G.rankPP)

/-- Specialize a subobject. -/
def sb (p : Sb (F X)) : Sb (G X) := o.sp p

/-- Arrow with graph specialization. -/
def Rel (f : Mor (F X) (F Y)) (g : Mor (G X) (G Y)) : Prop :=
  o.sb (F.graphSb f) = G.graphSb g

@[simp] lemma sb_bot : o.sb (⊥ : Sb (F X)) = ⊥ := o.sp_bot

@[simp] lemma sb_top : o.sb (⊤ : Sb (F X)) = ⊤ := o.sp_top

lemma sb_mono : Monotone (o.sb (X := X)) := o.mono

@[simp] lemma len_sb (p : Sb (F X)) :
    (Langlands.len E).sb (o.sb p) = o.scale * (Langlands.len D).sb p := o.len p

lemma sb_inc (u : Mor X Y) {p : Sb (F X)} {q : Sb (F Y)} (h : (F.map u).push p ≤ q) :
    (G.map u).push (o.sb p) ≤ o.sb q :=
  o.inc _ h

variable {o} {f : Mor (F X) (F Y)} {g : Mor (G X) (G Y)}

lemma Rel.unique {g' : Mor (G X) (G Y)} (h : o.Rel f g) (h' : o.Rel f g') : g = g' :=
  G.graphSb_inj.mp (h.symm.trans h')

private lemma force {x y : Sb (G X)} (h : x ≤ y) (he : (Langlands.len E).sb y = (Langlands.len E).sb x) :
    x = y := (eq_or_lt_of_le h).resolve_right fun hh ↦
  ((len_faithful E).sb_strictMono _ hh).ne he.symm

private lemma bill :
    (Langlands.len E).sb (G.graphSb g) = (Langlands.len E).sb (o.sb (F.graphSb f)) := by
  simpa using o.len_sb (⊤ : Sb (F X))

lemma rel_of_le (h : o.sb (F.graphSb f) ≤ G.graphSb g) : o.Rel f g := force h bill

lemma rel_of_ge (h : G.graphSb g ≤ o.sb (F.graphSb f)) : o.Rel f g :=
  (force h bill.symm).symm

lemma Rel.check (h : o.Rel f g)
    {p : Sb (F Z)} (a : Mor Z X) (b : Mor Z Y)
    (hp : ∀ z ∈ p, f (F.map a z) = F.map b z)
    (z) (hz : z ∈ o.sb p) : g (G.map a z) = G.map b z := by
  have h0 : (F.map (lift a b)).push p ≤ F.graphSb f := by
    rintro _ ⟨x, hx, rfl⟩
    rw [AF.map_lift_apply, AF.pair_mem_graphSb]
    exact hp x hx
  have h1 := o.sb_inc _ h0 ⟨z, hz, rfl⟩
  rwa [h, AF.map_lift_apply, AF.pair_mem_graphSb] at h1

variable (o)

lemma rel_map (a : Mor X Y) : o.Rel (F.map a) (G.map a) := by
  apply rel_of_ge
  rw [← AF.graphOver_top, ← AF.graphOver_top F, AF.graphOver_map, AF.graphOver_map]
  simpa only [sb_top] using o.sb_inc (lift (aid X) a) (p := ⊤) le_rfl

lemma rel_zero : o.Rel (0 : Mor (F X) (F Y)) 0 := by simpa using o.rel_map (0 : Mor X Y)

lemma rel_aid (X : C) : o.Rel (aid (F X)) (aid _) := by simpa using o.rel_map (aid X)

namespace Rel

variable {o}

lemma over (h : o.Rel f g) (p : Sb (F X)) :
    o.sb (F.graphOver f p) = G.graphOver g (o.sb p) := by
  refine force (le_inf ?_ ?_) (by simp)
  · exact Mor.push_le_iff.mp (o.sb_inc fst (by simp))
  · exact h ▸ o.sb_mono inf_le_right

lemma inc (h : o.Rel f g) {p q} (hp : f.push p ≤ q) :
    g.push (o.sb p) ≤ o.sb q := by
  rw [← G.snd_push_graphOver, ← h.over]
  exact o.sb_inc _ (by simpa)

lemma pre (h : o.Rel f g) (a : Mor Z X) : o.Rel (F.map a ≫ₐ f) (G.map a ≫ₐ g) := by
  apply rel_of_le
  intro z hz
  rw [AF.mem_graphSb, Mor.seq_apply, ← Mor.seq_apply (G.map fst), ← G.map_seq]
  exact h.check _ _ (fun x hx ↦ by simpa [AF.mem_graphSb] using hx) z hz

lemma seq {f' : Mor (F Y) (F Z)} {g' : Mor (G Y) (G Z)}
    (h : o.Rel f g) (h' : o.Rel f' g') : o.Rel (f ≫ₐ f') (g ≫ₐ g') := by
  let p := F.graphOver (F.map fst ≫ₐ f) (F.graphSb (f ≫ₐ f'))
  have hp : ∀ x ∈ p, f' (F.map snd x) = F.map (fst ≫ₐ snd) x := by
    intro x hx
    simp [p] at hx
    rw [← hx.2, hx.1, AF.map_seq, Mor.seq_apply]
  apply rel_of_le
  intro z hz
  let y := g (G.map fst z)
  have hm : G.pair z y ∈ o.sb p := by
    unfold p
    rw [(h.pre fst).over, AF.pair_mem_graphOver]
    exact ⟨hz, Mor.seq_apply ..⟩
  simpa [y] using h'.check _ _ hp _ hm

lemma add {f' : Mor (F X) (F Y)} {g' : Mor (G X) (G Y)}
    (h : o.Rel f g) (h' : o.Rel f' g') : o.Rel (f + f') (g + g') := by
  let p := F.graphOver (F.map fst ≫ₐ f) (F.graphSb (f + f'))
  have hp : ∀ x ∈ p,
      f' (F.map (fst ≫ₐ fst) x) = F.map ((fst ≫ₐ snd) - snd) x := by
    intro x hx
    simp [p] at hx ⊢
    rw [← hx.2, ← hx.1, add_sub_cancel_left]
  apply rel_of_le
  intro z hz
  let y := g (G.map fst z)
  have hm : G.pair z y ∈ o.sb p := by
    unfold p
    rw [(h.pre fst).over, AF.pair_mem_graphOver]
    exact ⟨hz, Mor.seq_apply ..⟩
  have he := h'.check _ _ hp _ hm
  simp [y] at he ⊢
  rw [he, add_sub_cancel]

lemma neg (h : o.Rel f g) : o.Rel (-f) (-g) := by simpa using h.seq (o.rel_map (-aid Y))

lemma sub {f' : Mor (F X) (F Y)} {g' : Mor (G X) (G Y)}
    (h : o.Rel f g) (h' : o.Rel f' g') : o.Rel (f - f') (g - g') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

lemma push_le (h : o.Rel f g) (p) : g.push (o.sb p) ≤ o.sb (f.push p) :=
  h.inc le_rfl

lemma le_pull (h : o.Rel f g) (q) : o.sb (f.pull q) ≤ g.pull (o.sb q) :=
  Mor.push_le_iff.mp (h.inc (Mor.push_le_iff.mpr le_rfl))

lemma cancels_mono (h : o.Rel f g) (hg : g.Monic) {a : Mor (F Z) (F X)} {b : Mor (G Z) (G X)}
    (hab : o.Rel (a ≫ₐ f) (b ≫ₐ g)) : o.Rel a b := by
  have hh := (hab.pre fst).sub (h.pre snd)
  have hh := hh.inc (p := F.graphSb a) (q := ⊥) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [AF.mem_graphSb] at hx
    simp [hx])
  apply rel_of_le
  rw [sb_bot] at hh
  rw [Mor.push_le_iff] at hh
  intro x hx
  apply hg
  simpa [sub_eq_zero] using hh hx

lemma inv {a : IsoA (F X) (F Y)} {b : IsoA (G X) (G Y)} (h : o.Rel a.hom b.hom) :
    o.Rel a.inv b.inv :=
  h.cancels_mono b.hom_monic (by simp [rel_aid])

lemma cancels_epi (h : o.Rel f g) (hg : g.Epic) {a : Mor (F Y) (F Z)} {b : Mor (G Y) (G Z)}
    (hab : o.Rel (f ≫ₐ a) (g ≫ₐ b)) : o.Rel a b := by
  have hh := ((h.seq (o.rel_map inl)).add (hab.seq (o.rel_map inr))).inc
    (p := ⊤) (q := F.graphSb a) (by
      rintro _ ⟨x, -, rfl⟩
      simpa only [AF.pair, Mor.add_apply, Mor.seq_apply] using
        (F.pair_mem_graphSb (f := a) (x := f x)).mpr rfl)
  apply rel_of_ge
  intro y hy
  obtain ⟨x, hx⟩ := hg (G.map fst y)
  rw [sb_top] at hh
  refine hh ⟨x, trivial, ?_⟩
  rw [AF.mem_graphSb] at hy
  simpa only [AF.pair, Mor.add_apply, Mor.seq_apply, hx, hy] using G.pair_eta y

lemma comp {A : Ac.{u}} [Abel A] [Measured A] {H : AF C A} {k : Mor (H X) (H Y)}
    {r : Obs G.rankPP H.rankPP} (hg : r.Rel g k) (h : o.Rel f g) :
    (r.comp o).Rel f k :=
  (congrArg r.sb h).trans hg

end Rel

lemma rel_id : (Obs.id F.rankPP).Rel f f := rfl

lemma rel_of_seq_graph {B : Ac.{u}} {U V : B} (A : AF B C)
    {f : Mor (F (A U)) (F (A V))} {g : Mor (G (A U)) (G (A V))}
    (h : o.sb ((A.seq F).graphSb f) = (A.seq G).graphSb g) :
    o.Rel f g := by
  let e := A.bipIso U V
  have hi : (F.map e.inv).push (F.graphSb f) ≤ (A.seq F).graphSb f := by
    rintro _ ⟨x, hx, rfl⟩
    change f (F.map (A.map fst) _) = F.map (A.map snd) _
    simpa [← Mor.seq_apply, ← AF.map_seq, e] using hx
  have hi := o.sb_inc _ hi
  rw [h] at hi
  apply rel_of_le
  intro y hy
  have hy := hi ⟨y, hy, rfl⟩
  change g (G.map (A.map fst) _) = G.map (A.map snd) _ at hy
  simpa [← Mor.seq_apply, ← AF.map_seq, e] using hy

variable [Tensor C]

/-- Arrow-level compatibility. -/
def Wr (o : Obs F.rankPP G.rankPP) (A : Active F) (B : Active G) : Prop :=
  ∀ ⦃X Y : C⦄ ⦃f : Mor (F X) (F Y)⦄ ⦃g : Mor (G X) (G Y)⦄ (Z : C),
    o.Rel f g → o.Rel (A.wr f Z) (B.wr g Z)

lemma wr_of_cyl (T : TensorPP F.pp.toRawPP) (S : TensorPP G.pp.toRawPP)
    (h : ∀ {X} (Y : C) (p : Sb (F X)), o.sb (T.cylSb Y p) = S.cylSb Y (o.sb p)) :
    o.Wr T.active S.active := by
  intro X Y f g Z hg
  apply o.rel_of_seq_graph (U := X) (V := Y) (tRight Z)
  rw [← T.cyl_graph, h, hg, S.cyl_graph]

variable {o} {A : Active F} {B : Active G}

lemma Rel.wr (h : o.Rel f g) (hw : o.Wr A B) (Z : C) :
    o.Rel (A.wr f Z) (B.wr g Z) := hw Z h

lemma Rel.wl (h : o.Rel f g) (hw : o.Wr A B) (Z : C) :
    o.Rel (A.wl Z f) (B.wl Z g) :=
  (o.rel_map _).seq ((hw Z h).seq (o.rel_map _))

end OAI.NumberTheory.Langlands.Obs
