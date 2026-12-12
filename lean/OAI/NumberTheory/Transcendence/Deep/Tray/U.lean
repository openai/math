module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Universal

/-!
# Functoriality and evaluations of the universal tray

See also Tray.UResidue.

* `Tray.U.map` on a commuting square (and decreasing the filtration
  length). The square commutes in residue log rings.
* `Tray.U.shorter` decreases filtration length.
* `T.plus L` is U for the identity input. `T.plusBase L` is the
  natural map from T.
* `Tray.U.eval` evaluates U at T with values in `T.plus L`. No
  choices of lifts in T needed! This means it is strictly natural.

`plus`, `eval`, `shorter` and the map operations immediately related
to them are all abbreviations in terms of `U` and `U.map`. So lemmas
about `U.map`, such as `map_base`, apply. E.g.

```
example (φ : T.Hom S) (h : L' ≤ L) :
    (φ.plus h).comp (T.plusBase L) = (S.plusBase L').comp φ :=
  U.map_base ..
```
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

variable {B B' B'' T S : Tray} {P P' P'' : PLRing}
    {f : B.res.Hom P} {f' : B'.res.Hom P'} {f'' : B''.res.Hom P''}
    {L L' L'' : ℕ∞}

section
variable (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res)

/-- Restrict along a square of inputs. -/
@[expose] def UBase.pull (d : UBase f' T) (b : B.Hom B') (p : P.Hom P')
    (h : p.comp f = f'.comp b.res) :
    UBase f T where
  base := d.base.comp b
  residue := d.residue.comp p
  comm := by rw [PLRing.Hom.comp_assoc, h, Hom.comp_res, ← d.comm]; rfl

@[simp] lemma UBase.pull_base (d : UBase f' T) :
    (d.pull b p h).base = d.base.comp b := rfl

@[simp] lemma UBase.pull_residue (d : UBase f' T) :
    (d.pull b p h).residue = d.residue.comp p := rfl

lemma UBase.pull_map (d : UBase f' T) (φ : T.Hom S) :
    (d.map φ).pull b p h = (d.pull b p h).map φ := rfl

/-- Restrict along a square of inputs. -/
@[expose] def UData.pull (d : UData f' T) (b : B.Hom B') (p : P.Hom P')
    (h : p.comp f = f'.comp b.res) : UData f T where
  toUBase := d.toUBase.pull b p h
  x a := d.x (p.ring a)
  m n := d.m (p.map n)
  red_x _ := d.red_x _
  red_m _ := d.red_m _

@[simp] lemma UData.pull_toUBase (d : UData f' T) :
    (d.pull b p h).toUBase = d.toUBase.pull b p h := rfl

@[simp] lemma UData.pull_x (d : UData f' T) (a) :
    (d.pull b p h).x a = d.x (p.ring a) := rfl

@[simp] lemma UData.pull_m (d : UData f' T) (n) :
    (d.pull b p h).m n = d.m (p.map n) := rfl

lemma UData.pull_map (d : UData f' T) (φ : T.Hom S) :
    (d.map φ).pull b p h = (d.pull b p h).map φ := rfl

end

namespace U
section
variable (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res)

/-- Functoriality in a commuting square. -/
def map (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res) :
    (B.U L f).Hom (B'.U L' f') :=
  lift ((data L' f').pull b p h) ((level L' f').mono hle)

@[simp] lemma map_data :
    (data L f).map (map hle b p h) = (data L' f').pull b p h :=
  lift_data ..

@[simp] lemma map_under :
    (under L f).map (map hle b p h) = (under L' f').pull b p h :=
  congrArg UData.toUBase (map_data ..)

@[simp] lemma map_base :
    (map hle b p h).comp (base L f) = (base L' f').comp b :=
  UData.congr_base (map_data ..)

@[simp] lemma map_residue :
    (map hle b p h).res.comp (residue L f) = (residue L' f').comp p :=
  UData.congr_residue (map_data ..)

@[simp] lemma map_x (a) :
    (map hle b p h).f0 (x L f a) = x L' f' (p.ring a) :=
  UData.congr_x (map_data ..) _

@[simp] lemma map_x_coe (a) :
    (map hle b p h).f (x L f a) = x L' f' (p.ring a) :=
  congrArg GA.Piece.val (map_x ..)

@[simp] lemma map_m (n) :
    (map hle b p h).map (m L f n) = m L' f' (p.map n) :=
  UData.congr_m (map_data ..) _

@[simp] lemma map_base_f (a) :
    (map hle b p h).f ((base L f).f a) = (base L' f').f (b.f a) :=
  Hom.congr_f (map_base hle b p h) a

@[simp] lemma map_base_f0 (a) :
    (map hle b p h).f0 ((base L f).f0 a) = (base L' f').f0 (b.f0 a) :=
  Hom.congr_f0 (map_base hle b p h) a

@[simp] lemma map_base_map (a) :
    (map hle b p h).map ((base L f).map a) = (base L' f').map (b.map a) :=
  Hom.congr_map (map_base hle b p h) a

@[simp] lemma map_residue_ring (a) :
    (map hle b p h).res.ring ((residue L f).ring a) = (residue L' f').ring (p.ring a) :=
  PLRing.Hom.congr_ring (map_residue hle b p h) a

@[simp] lemma map_residue_map (a) :
    (map hle b p h).res.map ((residue L f).map a) = (residue L' f').map (p.map a) :=
  PLRing.Hom.congr_map (map_residue hle b p h) a

lemma lift_map (d : UData f' T) (ha : T.At L') :
    (lift d ha).comp (map hle b p h) = lift (d.pull b p h) (ha.mono hle) :=
  unique _ _ _ (by rw [UData.map_comp, map_data, ← UData.pull_map, lift_data])

lemma lift_naturality (φ : T.Hom S) (d : UData f T) (d' : UData f' S)
    (ha : T.At L) (ka : S.At L')
    (e : d.map φ = d'.pull b p h) :
    φ.comp (lift d ha) = (lift d' ka).comp (map hle b p h) := by
  rw [lift_map, comp_lift _ _ _ (ka.mono hle), e]

end

/-- Changing the arrows (or just the commutation proof). -/
lemma map_congr {b b' : B.Hom B'} {p p' : P.Hom P'} {hle : L' ≤ L}
    {h : p.comp f = f'.comp b.res} {h' : p'.comp f = f'.comp b'.res}
    (eb : b = b') (ep : p = p') :
    map hle b p h = map hle b' p' h' := by subst b p; rfl

@[simp] lemma map_id (L : ℕ∞) (f : B.res.Hom P) :
    map le_rfl (.id B) (.id P) (by simp) = Hom.id (B.U L f) :=
  (generates L f).ext (by rw [map_data, UData.map_id]; exact UData.ext rfl (fun _ => rfl) (fun _ => rfl))

lemma square_comp {b : B.Hom B'} {p : P.Hom P'} (h : p.comp f = f'.comp b.res)
    {b' : B'.Hom B''} {p' : P'.Hom P''} (h' : p'.comp f' = f''.comp b'.res) :
    (p'.comp p).comp f = f''.comp (b'.comp b).res := by
  rw [PLRing.Hom.comp_assoc, h, ← PLRing.Hom.comp_assoc, h', Hom.comp_res]
  rfl

lemma comp_map
    (hle' : L'' ≤ L') (b' : B'.Hom B'') (p' : P'.Hom P'') (h' : p'.comp f' = f''.comp b'.res)
    (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res) :
    (map hle' b' p' h').comp (map hle b p h) =
      map (hle'.trans hle) (b'.comp b) (p'.comp p) (square_comp h h') := by
  apply (generates L f).ext
  rw [UData.map_comp, map_data, map_data, ← UData.pull_map, map_data]
  rfl

lemma map_isIso (L : ℕ∞) (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res)
    (hb : b.IsIso) (hp : p.IsIso) :
    (map (le_refl L) b p h).IsIso := by
  have k : (p.symm hp).comp f' = f.comp (b.symm hb).res := by
    apply hp.cancel_left.mp
    rw [← PLRing.Hom.comp_assoc, PLRing.Hom.comp_symm, PLRing.Hom.id_comp,
      ← PLRing.Hom.comp_assoc, h, PLRing.Hom.comp_assoc, ← Hom.comp_res,
      Hom.comp_symm, Hom.id_res, PLRing.Hom.comp_id]
  apply Hom.isIso (σ := map le_rfl _ _ k)
  · rw [comp_map, ← map_id]
    exact map_congr (Hom.symm_comp hb) (PLRing.Hom.symm_comp hp)
  · rw [comp_map, ← map_id]
    exact map_congr (Hom.comp_symm hb) (PLRing.Hom.comp_symm hp)

/-! ## Decrease filtration length -/

/-- Comparison in length. -/
abbrev shorter (hle : L' ≤ L) (f : B.res.Hom P) :
    (B.U L f).Hom (B.U L' f) :=
  map hle (.id B) (.id P) (by simp)

lemma shorter_refl (L : ℕ∞) (f : B.res.Hom P) :
    shorter (le_refl L) f = Hom.id _ :=
  map_id L f

lemma map_shorter (hle' : L'' ≤ L') (b : B.Hom B') (p : P.Hom P')
    (h : p.comp f = f'.comp b.res) (hle : L' ≤ L) :
    (map hle' b p h).comp (shorter hle f) = map (hle'.trans hle) b p h :=
  comp_map ..

lemma shorter_map (hle' : L'' ≤ L') (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom P')
    (h : p.comp f = f'.comp b.res) :
    (shorter hle' f').comp (map hle b p h) = map (hle'.trans hle) b p h :=
  comp_map ..

lemma shorter_comp (hle' : L'' ≤ L') (hle : L' ≤ L) (f : B.res.Hom P) :
    (shorter hle' f).comp (shorter hle f) = shorter (hle'.trans hle) f :=
  comp_map ..

lemma lift_shorter (hle : L' ≤ L) (d : UData f T) (ha : T.At L') :
    (lift d ha).comp (shorter hle f) = lift d (ha.mono hle) :=
  lift_map ..

lemma shorter_data (hle : L' ≤ L) (f : B.res.Hom P) :
    (data L f).map (shorter hle f) = data L' f :=
  map_data ..

lemma shorter_cancel (hle : L' ≤ L) {φ ψ : (B.U L' f).Hom T} :
    φ.comp (shorter hle f) = ψ.comp (shorter hle f) ↔ φ = ψ := by
  refine ⟨fun h => (generates L' f).ext ?_, fun h => by rw [h]⟩
  rw [← shorter_data hle, ← UData.map_comp, ← UData.map_comp, h]

/-- Universal property of shorter. -/
lemma shorter_lifts (hle : L' ≤ L) (ha : T.At L') (φ : (B.U L f).Hom T) :
    ∃ ψ, Hom.comp ψ (shorter hle f) = φ :=
  ⟨lift ((data L f).map φ) ha,
    (lift_shorter hle _ ha).trans (unique _ _ _ rfl).symm⟩

end U

/-! ## Plus -/

/-- The "plus" construction on a tray. Represents extension to a tray
at L together with lifts of all ring and log elements of residue. -/
abbrev plus (T : Tray) (L : ℕ∞) : Tray := T.U L (.id T.res)

/-- Natural map into plus. -/
abbrev plusBase (T : Tray) (L : ℕ∞) : T.Hom (T.plus L) := U.base L _

lemma plus_level (T : Tray) (L : ℕ∞) : (T.plus L).At L := U.level L _

lemma plusBase_res (T : Tray) (L : ℕ∞) :
    (T.plusBase L).res = U.residue L (.id T.res) := (U.comm ..).symm

namespace Hom

/-- Functoriality of plus. -/
abbrev plus (φ : T.Hom S) (hle : L' ≤ L) : (T.plus L).Hom (S.plus L') :=
  U.map hle φ φ.res (by simp)

lemma plus_base (φ : T.Hom S) (hle : L' ≤ L) :
    (φ.plus hle).comp (T.plusBase L) = (S.plusBase L').comp φ :=
  U.map_base ..

lemma plus_id (T : Tray) (L : ℕ∞) :
    (id T).plus (le_refl L) = id (T.plus L) :=
  (U.map_congr rfl id_res).trans (U.map_id ..)

lemma plus_comp {V : Tray} (ψ : S.Hom V) (φ : T.Hom S)
    (hle' : L'' ≤ L') (hle : L' ≤ L) :
    (ψ.comp φ).plus (hle'.trans hle) = (ψ.plus hle').comp (φ.plus hle) :=
  (U.map_congr rfl (comp_res _ _)).trans (U.comp_map ..).symm

lemma plus_shorter (T : Tray) (hle : L' ≤ L) :
    (id T).plus hle = U.shorter hle (.id T.res) :=
  U.map_congr rfl id_res

lemma IsIso.plus {φ : T.Hom S} (hφ : φ.IsIso) (L : ℕ∞) :
    (φ.plus (le_refl L)).IsIso :=
  U.map_isIso _ _ _ _ hφ hφ.res

/-- A morphism gives a point for the identity input. -/
@[expose, implicit_reducible]
def ubase (φ : T.Hom S) : UBase (.id T.res) S :=
  ⟨φ, φ.res, by simp⟩

@[simp] lemma ubase_base (φ : T.Hom S) : φ.ubase.base = φ := rfl

@[simp] lemma ubase_residue (φ : T.Hom S) : φ.ubase.residue = φ.res := rfl

lemma plusBase_lift (φ : T.Hom S) (ha : S.At L) :
    ∃ ψ, comp ψ (T.plusBase L) = φ := by
  obtain ⟨ψ, h⟩ := U.exists_under φ.ubase ha
  exact ⟨ψ, congrArg UBase.base h⟩

end Hom

lemma UBase.ext_id {d e : UBase (.id T.res) S} (h : d.base = e.base) : d = e :=
  UBase.ext h (d.comm.trans ((congrArg Hom.res h).trans e.comm.symm))

lemma UBase.ubase (d : UBase (.id T.res) S) : d.base.ubase = d :=
  UBase.ext_id rfl

lemma plusBase_retract (ha : T.At L) :
    ∃ ψ, Hom.comp ψ (T.plusBase L) = .id T :=
  (Hom.id T).plusBase_lift ha

/-! ## Evaluation -/

namespace U

/-- Evaluation into plus, without choosing any lifts. Forms a roof
`B.U L f → T.plus L ← T` with `T.plusBase L`. -/
abbrev eval (L : ℕ∞) (d : UBase f T) : (B.U L f).Hom (T.plus L) :=
  map le_rfl d.base d.residue d.comm

lemma eval_base (L : ℕ∞) (d : UBase f T) :
    (eval L d).comp (base L f) = (T.plusBase L).comp d.base :=
  map_base ..

lemma eval_residue (L : ℕ∞) (d : UBase f T) :
    (eval L d).res.comp (residue L f) = (T.plusBase L).res.comp d.residue := by
  rw [plusBase_res]; exact map_residue ..

lemma eval_under (L : ℕ∞) (d : UBase f T) :
    (under L f).map (eval L d) = d.map (T.plusBase L) :=
  UBase.ext (eval_base L d) (eval_residue L d)

set_option backward.isDefEq.respectTransparency false in
/-- Strict naturality of evaluation. -/
lemma eval_naturality (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom P')
    (h : p.comp f = f'.comp b.res)
    (φ : T.Hom S) (d : UBase f T) (d' : UBase f' S)
    (e : d.map φ = d'.pull b p h) :
    (φ.plus hle).comp (eval L d) = (eval L' d').comp (map hle b p h) := by
  rw [comp_map, comp_map]
  exact map_congr (congrArg UBase.base e) (congrArg UBase.residue e)

lemma plus_eval (φ : T.Hom S) (d : UBase f T) (L : ℕ∞) :
    (φ.plus le_rfl).comp (eval L d) = eval L (d.map φ) :=
  comp_map ..

lemma eval_map (b : B.Hom B') (p : P.Hom P') (h : p.comp f = f'.comp b.res)
    (d : UBase f' T) (L : ℕ∞) :
    (eval L d).comp (map le_rfl b p h) = eval L (d.pull b p h) :=
  comp_map ..

set_option backward.isDefEq.respectTransparency false in
lemma eval_shorter (hle : L' ≤ L) (d : UBase f T) :
    (eval L' d).comp (shorter hle f) =
      (shorter hle (.id T.res)).comp (eval L d) := by
  rw [map_shorter, shorter_map]

lemma eval_ubase (L : ℕ∞) (φ : T.Hom S) :
    eval L φ.ubase = φ.plus le_rfl := rfl

lemma eval_self {φ : (B.U L f).Hom T} {d : UBase f T}
    (h : (under L f).map φ = d) :
    (φ.plus le_rfl).comp (eval L (under L f)) = eval L d := by
  rw [plus_eval, h]

end U

/-! ## When lifts are unique -/

lemma UData.ext_J (h : T.J = ⊥) {d e : UData f T}
    (g : d.toUBase = e.toUBase) : d = e :=
  UData.ext (congrArg UBase.base g)
    (fun _ => (T.red_isIso h).ring_bijective.injective (by rw [red_x, red_x, g]))
    (fun _ => (T.red_isIso h).map_bijective.injective (by rw [red_m, red_m, g]))

namespace U

lemma ext_J (h : T.J = ⊥) {φ ψ : (B.U L f).Hom T}
    (e : (under L f).map φ = (under L f).map ψ) : φ = ψ :=
  (generates L f).ext (UData.ext_J h e)

/-- Direct evaluation if J is zero. -/
def directEval (d : UBase f T) (ha : T.At L) (_h : T.J = ⊥) :
    (B.U L f).Hom T :=
  (exists_under d ha).choose

section
variable (d : UBase f T) (ha : T.At L) (h : T.J = ⊥)

@[simp] lemma directEval_under :
    (under L f).map (directEval d ha h) = d :=
  (exists_under d ha).choose_spec

@[simp] lemma directEval_base : (directEval d ha h).comp (base L f) = d.base :=
  congrArg UBase.base (directEval_under d ha h)

@[simp] lemma directEval_residue :
    (directEval d ha h).res.comp (residue L f) = d.residue :=
  congrArg UBase.residue (directEval_under d ha h)

lemma eq_directEval {φ : (B.U L f).Hom T} (e : (under L f).map φ = d) :
    φ = directEval d ha h :=
  ext_J h (e.trans (directEval_under ..).symm)

lemma lift_directEval (d : UData f T) :
    lift d ha = directEval d.toUBase ha h :=
  eq_directEval _ _ _ (lift_under d ha)

end

lemma directEval_naturality (hle : L' ≤ L) (b : B.Hom B') (p : P.Hom P')
    (c : p.comp f = f'.comp b.res)
    (φ : T.Hom S) (d : UBase f T) (d' : UBase f' S)
    (ha : T.At L) (h : T.J = ⊥) (ka : S.At L') (k : S.J = ⊥)
    (e : d.map φ = d'.pull b p c) :
    φ.comp (directEval d ha h) = (directEval d' ka k).comp (map hle b p c) := by
  apply ext_J k
  rw [UBase.map_comp, UBase.map_comp, directEval_under, map_under, ← UBase.pull_map,
    directEval_under, e]

end U

lemma plusBase_cancel (k : S.J = ⊥) {φ ψ : (T.plus L).Hom S} :
    φ.comp (T.plusBase L) = ψ.comp (T.plusBase L) ↔ φ = ψ :=
  ⟨fun e => U.ext_J k (UBase.ext_id e), fun e => by rw [e]⟩

/-- Canonical retraction from plus for trays with zero PD ideal. -/
abbrev plusRetract (T : Tray) (ha : T.At L) (h : T.J = ⊥) :
    (T.plus L).Hom T :=
  U.directEval (Hom.id T).ubase ha h

lemma plusRetract_base (ha : T.At L) (h : T.J = ⊥) :
    (T.plusRetract ha h).comp (T.plusBase L) = .id T :=
  U.directEval_base ..

lemma plusRetract_natural (hle : L' ≤ L) (φ : T.Hom S)
    (ha : T.At L) (h : T.J = ⊥) (ka : S.At L') (k : S.J = ⊥) :
    φ.comp (T.plusRetract ha h) = (S.plusRetract ka k).comp (φ.plus hle) :=
  U.directEval_naturality _ _ _ _ _ _ _ _ _ _ _ (UBase.ext_id rfl)

lemma plusRetract_eval (d : UBase f T) (ha : T.At L) (h : T.J = ⊥) :
    (T.plusRetract ha h).comp (U.eval L d) = U.directEval d ha h :=
  U.eq_directEval _ _ _ (by rw [UBase.map_comp, U.eval_under,
    ← UBase.map_comp, plusRetract_base, UBase.map_id])

end OAI.NumberTheory.Transcendence.Tray
