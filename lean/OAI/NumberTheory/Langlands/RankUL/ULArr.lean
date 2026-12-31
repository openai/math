module

public import OAI.NumberTheory.Langlands.RankUL.ULHom
public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.CutsGap

/-! Homomorphisms and embeddings induced on ultraproducts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RankUL
open Filter Topology

variable {C : Ac}

section Partial
variable {I : Type*} {U : UFrame I} {S : I → RawPP C}
  {L : ∀ i, (S i).Length ℝ} {A : RankPP C}
  (Q : RankUL U L A)
  {R : RawPP C} {d : I → Prop} (hd : ∀ᶠ i in U.f, d i)
  (f : ∀ i, d i → R.Hom (S i))

open scoped Classical in
/-- Lift a partial family of homomorphisms into the UL. -/
def liftPartial (hd : ∀ᶠ i in U.f, d i) (f : ∀ i, d i → R.Hom (S i)) :
    R.Hom A where
  app p := Q.cls fun i => if h : d i then f i h p else ⊥
  app_top := by
    intro X
    exact (Q.cls_congr (q := fun _ => ⊤) (hd.mono fun i h => by simp [h])).trans Q.cls_top
  app_bot := by simp
  app_sup p q := by
    rw [← Q.cls_sup]
    exact Q.cls_congr (hd.mono fun i h => by simp [h])
  app_inf p q := by
    rw [← Q.cls_inf]
    exact Q.cls_congr (hd.mono fun i h => by simp [h])
  app_map _ p := by
    rw [← Q.cls_map]
    exact Q.cls_congr (hd.mono fun i h => by simp [h])
  app_pre _ p := by
    rw [← Q.cls_pre]
    exact Q.cls_congr (hd.mono fun i h => by simp [h])


theorem liftPartial_eq {X} (p : R.pred X) (q : ∀ i, (S i).pred X)
    (e : ∀ᶠ i in U.f, ∀ h, f i h p = q i) :
    Q.liftPartial hd f p = Q.cls q :=
  Q.cls_congr ((hd.and e).mono fun i hh => by rw [dite_eq_left hh.1]; exact hh.2 _)

theorem liftPartial_exists {X} (p : R.pred X) :
    ∃ q, Q.liftPartial hd f p = Q.cls q ∧ ∀ i h, f i h p = q i := by
  unfold liftPartial
  exact ⟨_, rfl, fun i h => by rw [dite_eq_left h]⟩
end Partial

section Descend

variable {I : Type} {U : UFrame I} {S : I → RawPP C}
  {L : ∀ i, (S i).Length ℝ} {A B : RankPP C}
  (Q : RankUL U L A) (f : (RawPP.pi S).Hom B)

theorem exists_ofProd
    (h : ∀ {X} (p : ∀ i, (S i).pred X),
      Tendsto (fun i => L i (p i)) U.f (𝓝 (B.len (f p)))) :
    ∃ e : A.Emb B, ∀ {X} (p : ∀ i, (S i).pred X), e (Q.cls p) = f p := by
  have len {X} (p : (RawPP.pi S).pred X) : B.len (f p) = A.len (Q.toHom p) :=
    tendsto_nhds_unique (h p) (Q.tendsto_len p)

  have ker {X} {p q : (RawPP.pi S).pred X} (e : Q.toHom p = Q.toHom q) : f p = f q := by
    rw [← B.strict.dist_eq_zero, RawPP.Length.dist, ← f.app_sup, ← f.app_inf, len, len,
      Q.toHom.app_sup, Q.toHom.app_inf, e]
    simp
  have surj : Q.toHom.Surjective := fun _ => Q.surj
  obtain ⟨g,hg⟩ := f.exists_descend Q.toHom surj (@ker)
  refine ⟨⟨g,?_⟩,fun p => hg p⟩
  intro X p
  obtain ⟨p,rfl⟩ := surj p
  rw [hg, len]

/-- If lengths of a product homomorphism are ultralimits, descend. -/
def ofProd
    (h : ∀ {X} (p : ∀ i, (S i).pred X),
      Tendsto (fun i => L i (p i)) U.f (𝓝 (B.len (f p)))) :
    A.Emb B :=
  (Q.exists_ofProd f h).choose

@[simp] theorem ofProd_cls (h) {X} (p : ∀ i, (S i).pred X) :
    Q.ofProd f h (Q.cls p) = f p :=
  (Q.exists_ofProd f h).choose_spec p

def descendEmb (R : RankUL U L B) : A.Emb B :=
  Q.ofProd R.toHom fun p => R.tendsto_len p

@[simp] theorem descendEmb_cls (R : RankUL U L B) {X} (p : ∀ i, (S i).pred X) :
    Q.descendEmb R (Q.cls p) = R.cls p :=
  Q.ofProd_cls _ _ p

end Descend

section Map

variable {I : Type} {J : Type*} {U : UFrame I} {V : UFrame J}
    {S : I → RawPP C} {T : J → RawPP C}
    {L : ∀ i, (S i).Length ℝ} {M : ∀ j, (T j).Length ℝ}
    {A B : RankPP C}
    (Q : RankUL U L A) (R : RankUL V M B) (r : V.Reindex U)
    (f : ∀ j, (S (r j)).Hom (T j))

def ofReindex (h : ∀ j {X} (p : (S (r j)).pred X), M j (f j p) = L (r j) p) :
    A.Emb B :=
  Q.ofProd (R.lift fun j => (f j).comp (RawPP.proj S (r j))) <| by
    intro X p
    change Tendsto _ _ (𝓝 (B.len (R.cls fun j => f j (p (r j)))))
    rw [← r.map_eq, tendsto_map'_iff]
    exact (R.tendsto_len _).congr fun j => h j _

@[simp] theorem ofReindex_cls (h) {X} (p : ∀ i, (S i).pred X) :
    Q.ofReindex R r f h (Q.cls p) = R.cls (fun j => f j (p (r j))) :=
  Q.ofProd_cls _ _ p

end Map

variable {I : Type} {J : Type*} {U : UFrame I} {V : UFrame J}
    {S : I → RankPP C} {T : J → RankPP C}
    {A B : RankPP C}
    (Q : RankPP.UL U S A) (R : RankPP.UL V T B) (r : V.Reindex U)
    (f : ∀ j, (S (r j)).Emb (T j))


/-- Induced embedding, with reindexing. -/
def reindexEmb : A.Emb B :=
  Q.ofReindex R r (fun j => (f j).toHom) (fun j _ p => (f j).len_app p)

@[simp] theorem reindexEmb_cls {X} (p : ∀ i, (S i).pred X) :
    Q.reindexEmb R r f (Q.cls p) = R.cls (fun j => f j (p (r j))) :=
  Q.ofReindex_cls ..

variable {T' : I → RankPP C} (R' : RankPP.UL U T' B) (g : ∀ i, (S i).Emb (T' i))

/-- Induced embedding. -/
def mapEmb : A.Emb B := Q.reindexEmb R' (.id U) g

@[simp] theorem mapEmb_cls {X} (p : ∀ i, (S i).pred X) :
    Q.mapEmb R' g (Q.cls p) = R'.cls (fun i => g i (p i)) :=
  Q.reindexEmb_cls ..

end OAI.NumberTheory.Langlands.RankUL
