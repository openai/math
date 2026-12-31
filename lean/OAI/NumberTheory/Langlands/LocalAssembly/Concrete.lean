module

public import OAI.NumberTheory.Langlands.LocalAssembly.Formation
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.NumberTheory.Langlands.LocalFieldTime

/-!
# Fitting the concrete local Weil group into the atlas
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.LocalAssembly

open WeilAtlas LocalWeil

variable [CFT.LocalFormation]
  {B K L : LObj}

structure Concrete (T : Atlas P B) (a : Arrow B K) where
  incl : LocalWeil K →ₜ* T.W
  emb : IsClosedEmbedding incl
  comm (x) : T.gal (incl x) = a.galMap (toGalois K x)
  lift (w) : T.gal w ∈ a.range → ∃ x, incl x = w

variable {T : Atlas P B} {a : Arrow B K} (p : Concrete T a)

@[expose] def Concrete.pin : Pin T a (LocalWeil K) :=
  { p with gal := toGalois K }

abbrev Concrete.cl : LocalWeil K →ₜ* Kˣ := p.pin.cl

@[expose] def wmap (f : Arrow K L) := map f.toClosureHom (cf f)

@[expose] def Concrete.over (f : Arrow K L) : Concrete T (f.comp a) :=
  let emb := isOpenEmbedding_map f.toClosureHom (cf f)
  let q := p.pin.extend f (wmap f) (toGalois L) (toGalois_map _ _)
    ⟨emb.isEmbedding, (wmap f).toMonoidHom.range.isClosed_of_isOpen emb.isOpen_range⟩
    (fun _ h => (range_map f.toClosureHom (cf f)).ge h)
  { incl := q.incl
    emb := q.emb
    comm := q.comm
    lift := q.lift }

theorem Concrete.strict (f : Arrow K L) :
    p.pin.Strict (p.over f).pin f (wmap f).toMonoidHom :=
  ⟨rfl, fun _ => rfl⟩

structure Concrete.Legit : Prop where
  criterion (b : LocalWeil K →ₜ* Kˣ) : ClassCriterion K b ↔ b = p.cl
  time (w) : localTime K (p.cl w) = ntime K w

theorem Concrete.Legit.eq {p : Concrete T a} (h : p.Legit) :
    p.cl = classArith K :=
  ((h.criterion _).mp (classCriterion_classArith_of_exists K
    ⟨_, (h.criterion _).mpr rfl⟩)).symm

@[expose] def Available (T : Atlas P K) (f : Arrow K L) : Prop :=
  ∃ p : Concrete T (.id K), p.Legit ∧ (p.over f).Legit

end OAI.NumberTheory.Langlands.LocalAssembly
