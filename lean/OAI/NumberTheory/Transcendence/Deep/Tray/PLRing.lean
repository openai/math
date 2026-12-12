module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Lift

/-!
# Elementary PLRing API

Factorization, isomorphisms; used especially for residue log rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PLRing.Hom

open Function

variable {P Q R : PLRing} {f : P.Hom Q}

lemma congr_ring {g : P.Hom Q} (e : f = g) (a : P.A) :
    f.ring a = g.ring a := e ▸ rfl

lemma congr_map {g : P.Hom Q} (e : f = g) (m : P.M) :
    f.map m = g.map m := e ▸ rfl

lemma congr_term {g : P.Hom Q} (e : f = g) (z : P.Term) :
    f.term z = g.term z := e ▸ rfl

lemma cancel_left (hr : Injective f.ring) (hm : Injective f.map)
    {g h : R.Hom P} (e : f.comp g = f.comp h) : g = h :=
  ext (RingHom.ext fun x => hr (congr_ring e x))
      (MonoidHom.ext fun m => hm (congr_map e m))

lemma cancel_right (hr : Surjective f.ring) (hm : Surjective f.map)
    {g h : Q.Hom R} (e : g.comp f = h.comp f) : g = h :=
  ext (RingHom.ext fun x => by obtain ⟨y, rfl⟩ := hr x; exact congr_ring e y)
      (MonoidHom.ext fun m => by obtain ⟨n, rfl⟩ := hm m; exact congr_map e n)

lemma term_injective :
    Injective f.term ↔ Injective f.ring ∧ Injective f.map :=
  Sum.map_injective

lemma term_surjective :
    Surjective f.term ↔ Surjective f.ring ∧ Surjective f.map :=
  Sum.map_surjective

/-- A function lift through injective map is automatically a morphism. -/
def liftInj (hr : Injective f.ring) (hm : Injective f.map)
    (g : R.Hom Q) (u : R.A → P.A) (v : R.M → P.M)
    (hu : ∀ x, f.ring (u x) = g.ring x) (hv : ∀ m, f.map (v m) = g.map m) :
    R.Hom P where
  ring := {
    toFun := u
    map_zero' := hr (by simp [hu])
    map_one' := hr (by simp [hu])
    map_add' _ _ := hr (by simp [hu])
    map_mul' _ _ := hr (by simp [hu])
  }
  log := {
    map := {
      toFun := v
      map_one' := hm (by simp [hv])
      map_mul' _ _ := hm (by simp [hv])
    }
    comm m := hr ((f.comm (v m)).symm.trans (by rw [hv, g.comm]; exact (hu _).symm))
  }

section
variable (hr : Injective f.ring) (hm : Injective f.map)
    (g : R.Hom Q) (u : R.A → P.A) (v : R.M → P.M)
    (hu : ∀ x, f.ring (u x) = g.ring x) (hv : ∀ m, f.map (v m) = g.map m)

@[simp] lemma liftInj_ring (x) :
    (liftInj hr hm g u v hu hv).ring x = u x := rfl

@[simp] lemma liftInj_map (m) :
    (liftInj hr hm g u v hu hv).map m = v m := rfl

@[simp] lemma comp_liftInj : f.comp (liftInj hr hm g u v hu hv) = g :=
  ext (RingHom.ext hu) (MonoidHom.ext hv)

lemma exists_liftInj (ha : ∀ x, ∃ y, f.ring y = g.ring x)
    (hb : ∀ m, ∃ n, f.map n = g.map m)
    (hr : Injective f.ring) (hm : Injective f.map) :
    ∃ h, f.comp h = g := by
  choose u hu using ha
  choose v hv using hb
  exact ⟨_, comp_liftInj hr hm g u v hu hv⟩

end

section
variable (hs : f.log.IsStrict) (hr : R.log.IsLog)
    (g : P.Hom R) (k : Q.A →+* R.A) (e : k.comp f.ring = g.ring)

/-- Descend through a strict morphism, given ring map. See also
`strict_desc`, `strict_ext` in Frob/LiftSquare. -/
def desc : Q.Hom R :=
  ⟨k, hs.desc hr k (g.log.ofEq e.symm)⟩

@[simp] lemma desc_ring : (desc hs hr g k e).ring = k := rfl

@[simp] lemma desc_comp : (desc hs hr g k e).comp f = g :=
  ext e (MonoidHom.ext (hs.desc_apply _ _ _))

@[simp] lemma desc_map (m : P.M) :
    (desc hs hr g k e).map (f.map m) = g.map m :=
  congr_map (desc_comp hs hr g k e) m

include hs hr in
lemma strict_cancel {a b : Q.Hom R} (ek : a.ring = b.ring) :
    a.comp f = b.comp f ↔ a = b :=
  ⟨fun t => ext ek (congrArg Prelog.Hom.map
    (hs.ext hr (ψ := a.log) (τ := b.log.ofEq ek.symm) (congr_map t))),
   fun h => h ▸ rfl⟩

end

/-- Isomorphism of pre-log rings. -/
structure IsIso (f : P.Hom Q) : Prop where
  ring_bijective : Bijective f.ring
  map_bijective : Bijective f.map

lemma term_bijective_iff : Bijective f.term ↔ f.IsIso := by
  rw [Bijective, term_injective, term_surjective]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

lemma IsIso.term_bijective (h : f.IsIso) : Bijective f.term := term_bijective_iff.mpr h

lemma isIso {g : Q.Hom P}
    (hl : g.comp f = id P) (hr : f.comp g = id Q) : f.IsIso := by
  have l : LeftInverse g.term f.term := fun x => by rw [← comp_term, hl, id_term]
  have r : RightInverse g.term f.term := fun x => by rw [← comp_term, hr, id_term]
  exact term_bijective_iff.mp ⟨l.injective, r.surjective⟩

lemma id_isIso : (id P).IsIso := isIso (g := id P) rfl rfl

lemma IsIso.comp {g : Q.Hom R} (k : g.IsIso) (h : f.IsIso) : (g.comp f).IsIso where
  ring_bijective := k.ring_bijective.comp h.ring_bijective
  map_bijective := k.map_bijective.comp h.map_bijective

def ringEquiv (f : P.Hom Q) (h : f.IsIso) : P.A ≃+* Q.A :=
  RingEquiv.ofBijective f.ring h.ring_bijective

def mulEquiv (f : P.Hom Q) (h : f.IsIso) : P.M ≃* Q.M :=
  MulEquiv.ofBijective f.map h.map_bijective

def symm (f : P.Hom Q) (h : f.IsIso) : Q.Hom P :=
  liftInj h.ring_bijective.injective h.map_bijective.injective (id Q)
    (f.ringEquiv h).symm (f.mulEquiv h).symm
    (f.ringEquiv h).apply_symm_apply (f.mulEquiv h).apply_symm_apply

section
variable (h : f.IsIso)

@[simp] lemma symm_comp : (f.symm h).comp f = id P :=
  ext (RingHom.ext fun x => (f.ringEquiv h).symm_apply_apply x)
      (MonoidHom.ext fun m => (f.mulEquiv h).symm_apply_apply m)

@[simp] lemma comp_symm : f.comp (f.symm h) = id Q :=
  comp_liftInj ..

@[simp] lemma symm_ring_apply (x) : (f.symm h).ring (f.ring x) = x :=
  congr_ring (symm_comp h) x

@[simp] lemma ring_symm_apply (x) : f.ring ((f.symm h).ring x) = x :=
  congr_ring (comp_symm h) x

@[simp] lemma symm_map_apply (m) : (f.symm h).map (f.map m) = m :=
  congr_map (symm_comp h) m

@[simp] lemma map_symm_apply (m) : f.map ((f.symm h).map m) = m :=
  congr_map (comp_symm h) m

@[simp] lemma symm_term_apply (z) : (f.symm h).term (f.term z) = z := by
  rw [← comp_term, symm_comp, id_term]

@[simp] lemma term_symm_apply (z) : f.term ((f.symm h).term z) = z := by
  rw [← comp_term, comp_symm, id_term]

@[simp] lemma ringEquiv_apply (x) : f.ringEquiv h x = f.ring x := rfl

@[simp] lemma ringEquiv_symm_apply (x) :
    (f.ringEquiv h).symm x = (f.symm h).ring x := rfl

@[simp] lemma mulEquiv_apply (x) : f.mulEquiv h x = f.map x := rfl

@[simp] lemma mulEquiv_symm_apply (x) :
    (f.mulEquiv h).symm x = (f.symm h).map x := rfl

lemma IsIso.symm : (f.symm h).IsIso := isIso (comp_symm h) (symm_comp h)

include h

lemma IsIso.cancel_left {a b : R.Hom P} :
    f.comp a = f.comp b ↔ a = b :=
  ⟨Hom.cancel_left h.ring_bijective.injective h.map_bijective.injective, congrArg _⟩

lemma IsIso.cancel_right {a b : Q.Hom R} :
    a.comp f = b.comp f ↔ a = b :=
  ⟨Hom.cancel_right h.ring_bijective.surjective h.map_bijective.surjective, fun e => e ▸ rfl⟩

lemma IsIso.of_comp_left {a : R.Hom P} (ha : (f.comp a).IsIso) : a.IsIso := by
  simpa only [← comp_assoc, symm_comp, id_comp] using h.symm.comp ha

lemma IsIso.of_comp_right {a : Q.Hom R} (ha : (a.comp f).IsIso) : a.IsIso := by
  simpa only [comp_assoc, comp_symm, comp_id] using ha.comp h.symm

lemma IsIso.strict : f.log.IsStrict := .of_bijective h.map_bijective

lemma IsIso.isLog (hp : P.log.IsLog) : Q.log.IsLog := by
  intro u
  let m := hp.unit (Units.map (f.symm h).ring u)
  refine ⟨f.map m, ?_, ?_⟩
  · change Q.α (f.map (hp.unit _)) = _
    rw [f.comm, hp.α_unit]
    exact ring_symm_apply h _
  · intro n hn
    apply h.symm.map_bijective.injective
    rw [symm_map_apply]
    apply hp.eq_unit
    rw [(f.symm h).comm, hn]
    rfl

lemma IsIso.isLog_iff : P.log.IsLog ↔ Q.log.IsLog :=
  ⟨h.isLog, h.symm.isLog⟩

lemma IsIso.cancel [IsCancelMul P.M] : IsCancelMul Q.M :=
  h.symm.map_bijective.injective.isCancelMul _ (map_mul _)

end

lemma IsIso.of_strict (hp : P.log.IsLog) (hq : Q.log.IsLog)
    (hs : f.log.IsStrict) (hb : Bijective f.ring) : f.IsIso := by
  let a := RingEquiv.ofBijective f.ring hb
  have hl : a.symm.toRingHom.comp f.ring = (id P).ring :=
    RingHom.ext fun x => a.symm_apply_apply x
  let g := desc hs hp (id P) a.symm.toRingHom hl
  have k : g.comp f = id P := desc_comp ..
  apply isIso k
  rw [← strict_cancel hs hq (RingHom.ext fun x => a.apply_symm_apply x)]
  rw [comp_assoc, k, comp_id, id_comp]

/-- Surjective local ring map gives surjectivity on log for strict maps. -/
lemma map_surjective_of_local (hp : P.log.IsLog) (hq : Q.log.IsLog)
    (hs : f.log.IsStrict) (hr : Surjective f.ring)
    (hl : ∀ x, IsUnit (f.ring x) → IsUnit x) :
    Surjective f.map := by
  intro m
  obtain ⟨n, u, rfl⟩ := hs.surj hq m
  obtain ⟨x, hx⟩ := hr u
  have hu := hl x (hx ▸ u.isUnit)
  refine ⟨n * hp.unit hu.unit, ?_⟩
  rw [map_mul, f.log.map_unit hp hq,
    show Units.map f.ring hu.unit = u from Units.ext hx]

lemma unit_ratio (hp : P.log.IsLog) (hq : Q.log.IsLog)
    (hs : f.log.IsStrict) (hl : ∀ x, IsUnit (f.ring x) → IsUnit x)
    {m n : P.M} :
    f.map m = f.map n ↔
    ∃ u : P.Aˣ, m = n * hp.unit u ∧ f.ring u = 1 := by
  simpa only [map_one, mul_one, one_mul, eq_comm (a := (1 : Q.Aˣ)),
      Units.ext_iff, Units.coe_map, Units.val_one] using! hs.eq_local hp hq hl m n 1 1

end OAI.NumberTheory.Transcendence.PLRing.Hom
