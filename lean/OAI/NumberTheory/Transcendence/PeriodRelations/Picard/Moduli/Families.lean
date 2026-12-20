module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Charts

/-!
# Family classes

Line bundle families modulo line bundles from the base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

@[simp] theorem line_id {Y : Scheme.{0}} (L : Y.Line) : (𝟙 Y : Y ⟶ Y).lineMap L = L := by
  rw [Scheme.Hom.id_lineMap]; rfl

variable (X : SchFT k) (T : Base k)

/-- External lines (up to isomorphism). -/
def external : Subgroup (prod X T).Line where
  carrier := {L | ∃ M, L.Isomorphic ((snd X T).lineMap M)}
  mul_mem' := by
    rintro _ _ ⟨M,h⟩ ⟨N,h'⟩
    exact ⟨M * N, by rw [map_mul]; exact h.mul h'⟩
  one_mem' := ⟨1, by rw [map_one]⟩
  inv_mem' := by
    rintro _ ⟨M,h⟩
    exact ⟨M⁻¹, by rw [map_inv]; exact h.inv⟩

abbrev Fam := Additive ((prod X T).Line ⧸ external X T)

namespace Fam
variable {X T} {U V : Base k}

def ofLine (L : (prod X T).Line) : Fam X T := Additive.ofMul (QuotientGroup.mk L)

variable {L M : (prod X T).Line} {z : Point X}

theorem mul (L M : (prod X T).Line) : ofLine (L * M) = ofLine L + ofLine M := rfl

theorem rep (x : Fam X T) : ∃ L, ofLine L = x :=
  QuotientGroup.mk'_surjective _ x

theorem eq_iff :
    ofLine L = ofLine M ↔ ∃ N, L.Isomorphic (M * (snd X T).lineMap N) := by
  have : ofLine L = ofLine M ↔ L / M ∈ external X T :=
    QuotientGroup.eq_iff_div_mem
  rw [this]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N, by simpa using (LineBundle.Isomorphic.refl M).mul h⟩
  · rintro ⟨N,h⟩
    exact ⟨N, by simpa [div_eq_inv_mul] using (LineBundle.Isomorphic.refl M⁻¹).mul h⟩

theorem of_iso (e : L.Isomorphic M) : ofLine L = ofLine M :=
  eq_iff.mpr ⟨1, by rwa [map_one,mul_one]⟩

theorem iso (h : Normalized z L) (h' : Normalized z M) (e : ofLine L = ofLine M) :
    L.Isomorphic M := by
  obtain ⟨N,hN⟩ := eq_iff.mp e
  have r := hN.pull (sec z T)
  rw [h,map_mul,h',one_mul,← line_comp,sec_snd,line_id] at r
  exact hN.trans (by simpa using (LineBundle.Isomorphic.refl M).mul (r.symm.pull (snd X T)))

theorem rep_norm (x : Fam X T) (z : Point X) :
    ∃ L, Normalized z L ∧ ofLine L = x := by
  obtain ⟨M,rfl⟩ := rep x
  let P := (sec z T).lineMap M
  refine ⟨M / (snd X T).lineMap P, ?_, eq_iff.mpr ⟨P⁻¹, ?_⟩⟩
  · rw [Normalized,map_div,← line_comp,sec_snd,line_id]; exact div_self' P
  · rw [map_inv,div_eq_mul_inv]

def pull (f : T ⟶ U) : Fam X U →+ Fam X T :=
  (QuotientGroup.map _ _ (act X f).lineMap (by
    rintro _ ⟨N,h⟩
    refine ⟨f.left.lineMap N, ?_⟩
    rw [← line_comp, ← act_snd,line_comp]
    exact h.pull _)).toAdditive

theorem pull_ofLine (f : T ⟶ U) (M : (prod X U).Line) :
    pull f (ofLine M) = ofLine ((act X f).lineMap M) := rfl

@[simp] theorem pull_id (x : Fam X T) : pull (𝟙 _) x = x := by
  obtain ⟨M,rfl⟩ := rep x
  rw [pull_ofLine, act_id, line_id]

theorem pull_comp (f : T ⟶ U) (g : U ⟶ V) (x : Fam X V) :
    pull (f ≫ g) x = pull f (pull g x) := by
  obtain ⟨M,rfl⟩ := rep x
  rw [pull_ofLine,pull_ofLine,pull_ofLine,act_comp,line_comp]

end Fam

variable {X T} {U : Base k}

section
variable {Y Z : Scheme.{0}}

theorem unit_surjective (f : Y ⟶ Z) [IsOpenImmersion f] :
    Function.Surjective (unit f) := by
  intro v
  obtain ⟨u,h⟩ := f.rawMap_surjective v.val
  use LineBundle.unitize u
  apply Units.ext; rw [unit_val,← h]
  funext x
  have hu := (f.isUnit_rawMap u x).mp (by rw [h]; exact v.isUnit.map (Pi.evalRingHom Y.Os x))
  rw [Scheme.Hom.rawMap_apply, LineBundle.unitize_apply hu]
  rfl

theorem unit_eq (f : Y ⟶ Z) [IsOpenImmersion f] (u v) :
    unit f u = unit f v ↔ ∀ x ∈ Set.range f, u.val x = v.val x := by
  rw [Units.ext_iff,unit_val,unit_val,funext_iff]
  simp only [Scheme.Hom.rawMap_apply, Set.forall_mem_range]
  refine forall_congr' fun x => Function.Injective.eq_iff ?_
  exact (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1

private theorem field_inj (h : IsField Γ(Z, ⊤)) (f : Y ⟶ Z) (x : Y) {u v : Z.Raw}
    (hu : (1 : Z.Line).Reg u) (hv : (1 : Z.Line).Reg v)
    (e : f.rawMap u = f.rawMap v) : u = v := by
  let S := Z.regOnSubring Set.univ
  let := (Z.globalRawEquiv.symm.isField h).toField
  have inj := (((Pi.evalRingHom Y.Os x).comp f.rawMap).comp S.subtype).injective
  exact congrArg Subtype.val (@inj ⟨u,fun _ _ => (hu _).scheme⟩ ⟨v,fun _ _ => (hv _).scheme⟩
    (congrFun e x))

end

variable (X) in
instance (f : T ⟶ U) [IsOpenImmersion f.left] : IsOpenImmersion (act X f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (act_pb X f).flip inferInstance

theorem mem_act (f : T ⟶ U) (x : prod X U) :
    x ∈ Set.range (act X f) ↔ snd X U x ∈ Set.range f.left := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [← Scheme.Hom.comp_apply,act_snd]
    exact ⟨_,rfl⟩
  · rintro ⟨y,h⟩
    obtain ⟨z,rfl,-⟩ := Scheme.exists_preimage_of_isPullback (act_pb X f) x y h.symm
    exact ⟨_,rfl⟩

variable {L M N : (prod X T).Line} {z : Point X}

structure Arrow (z : Point X) (L M : (prod X T).Line) (u) : Prop where
  eqn : (prod X T).principalLine u * L = M
  norm : unit (sec z T) u = 1

theorem arrow_exists (h : Normalized z L) (h' : Normalized z M)
    (e : Fam.ofLine L = Fam.ofLine M) : ∃ u, Arrow z L M u :=
  let ⟨_,a,b⟩ := h.unit_iso h' (Fam.iso h h' e)
  ⟨_,a,b⟩

theorem Arrow.trans {u v} (h : Arrow z L M u) (h' : Arrow z M N v) :
    Arrow z L N (v * u) :=
  ⟨by rw [map_mul,mul_assoc,h.eqn,h'.eqn], by rw [map_mul,h.norm,h'.norm,one_mul]⟩

theorem Arrow.pull {u} (h : Arrow z L M u) (f : U ⟶ T) :
    Arrow z ((act X f).lineMap L) ((act X f).lineMap M) (unit (act X f) u) :=
  ⟨by rw [principal_unit,← map_mul,h.eqn],
    by rw [← unit_comp,sec_act,unit_comp,h.norm,map_one]⟩

section Rigidity
variable [IsProjective X.π] [IsIntegral (Fiber X)]

private theorem eval_one (z : Point X) :
    Evaluates (fun _ : Unit => z) (1 : (Fiber X).Line) := by
  have := IsProjective.isProper (snd X (star k))
  intro v hv
  simp only [map_one] at hv
  have r := (hv ()).pull (snd X (star k))
  rw [map_one] at r
  have e : (sec z (star k)).rawMap ((snd X (star k)).rawMap (v ())) = v () := by
    rw [← raw_comp,sec_snd,Scheme.Hom.id_rawMap]; rfl
  exact ⟨_, ⟨r,fun _ => e⟩, fun _ h => field_inj
    (isField_of_universallyClosed k (snd X (star k))) _ (default : Sp k)
    h.1 r ((h.2 ()).trans e.symm)⟩

private theorem arrow_affine {A : Type} [CommRing A] {a : Sp A ⟶ Sp k}
    {L M : (prod X (base a)).Line} {u v}
    (h : Arrow z L M u) (h' : Arrow z L M v) : u = v := by
  have e := mul_right_cancel (h.eqn.trans h'.eqn.symm)
  have r := Scheme.reg_principalLine _ (u / v)
  rw [map_div,e,div_self'] at r
  have ev := (eval_one z).constant (a := a)
  rw [constant,map_one] at ev
  apply div_eq_one.mp
  apply Units.ext
  apply (ev (fun _ => 1) (fun _ => by rw [map_one]; exact LineBundle.reg_one _)).unique
  · exact ⟨r,fun _ => by rw [← unit_val,map_div,h.norm,h'.norm,div_self']; rfl⟩
  · exact ⟨LineBundle.reg_one _,fun _ => map_one _⟩

theorem Arrow.uniq {u v} (h : Arrow z L M u) (h' : Arrow z L M v) : u = v := by
  apply Units.ext; funext x
  obtain ⟨n⟩ : Nonempty (Nbd T (snd X T x)) := inferInstance
  exact (unit_eq _ _ _).mp (arrow_affine (h.pull n.j) (h'.pull n.j)) x ((mem_act ..).mpr n.mem)

end Rigidity

/-- Splice raw units. -/
def patch {Y : Scheme.{0}} {I : Type} (u : I → Y.Rawˣ) (i : Y → I) : Y.Rawˣ where
  val x := (u (i x)).val x
  inv x := (u (i x))⁻¹.val x
  val_inv := funext fun x => congrFun (u (i x)).val_inv x
  inv_val := funext fun x => congrFun (u (i x)).inv_val x

/-- Zariski cover of a base. -/
structure Cover (T : Base k) where
  I : Type
  obj : I → Base k
  j (i) : obj i ⟶ T
  [imm (i) : IsOpenImmersion (j i).left]
  covers (x : T.left) : ∃ i, x ∈ Set.range (j i).left

namespace Cover
attribute [instance] imm
variable (C : Cover T)

def index (x : prod X T) := (C.covers (snd X T x)).choose

theorem line_ext (e : ∀ i, (act X (C.j i)).lineMap L = (act X (C.j i)).lineMap M) :
    L = M := by
  apply LineBundle.ext_pull
  intro x
  obtain ⟨i,hi⟩ := C.covers (snd X T x)
  exact ⟨_, _, inferInstance, (mem_act ..).mpr hi, e i⟩

open Filter

theorem eventually {x : T.left} (i : C.I) (hi : x ∈ Set.range (C.j i).left) :
    ∀ᶠ n : Nbd T x in atTop, ∃ f, f ≫ C.j i = n.j := by
  obtain ⟨m,hm⟩ := Nbd.small (C.j i).left.opensRange hi
  filter_upwards [eventually_ge_atTop m] with n hn
  exact openLift _ _ (Set.Subset.trans hn hm)

theorem ext [IsProjective X.π] [IsIntegral (Fiber X)] (z : Point X)
    {s t : Fam X T} (e : ∀ i, Fam.pull (C.j i) s = Fam.pull (C.j i) t) : s = t := by
  obtain ⟨L,h,rfl⟩ := Fam.rep_norm s z
  obtain ⟨M,h',rfl⟩ := Fam.rep_norm t z
  have ex (i) : ∃ u,
      Arrow z ((act X (C.j i)).lineMap L) ((act X (C.j i)).lineMap M) (unit (act X (C.j i)) u) := by
    obtain ⟨v,hv⟩ := arrow_exists (h.pull (C.j i)) (h'.pull _) (e i)
    obtain ⟨u,rfl⟩ := unit_surjective (act X (C.j i)) v
    exact ⟨_,hv⟩
  choose u hu using ex
  let v := patch u C.index
  apply Fam.of_iso
  apply LineBundle.isomorphic_iff.mpr
  refine ⟨v, C.line_ext fun i => ?_⟩
  have eq : unit (act X (C.j i)) v = unit (act X (C.j i)) (u i) := by
    rw [unit_eq]; intro x hx
    have aux (j) (hj : snd X T x ∈ Set.range (C.j j).left) :
        ∀ᶠ n : Nbd T (snd X T x) in atTop,
          Arrow z ((act X n.j).lineMap L) ((act X n.j).lineMap M) (unit (act X n.j) (u j)) := by
      filter_upwards [C.eventually j hj] with n hn
      obtain ⟨f,hf⟩ := hn
      rw [← hf,act_comp,line_comp,line_comp,unit_comp]
      exact (hu j).pull f
    obtain ⟨n,a,b⟩ := ((aux (C.index x) (C.covers _).choose_spec).and
      (aux i ((mem_act ..).mp hx))).exists
    exact (unit_eq _ _ _).mp (a.uniq b) x ((mem_act ..).mpr n.mem)
  rw [map_mul,← principal_unit,eq,(hu i).eqn]

/-- Strict gluing. -/
theorem glue_line (L : ∀ i, (prod X (C.obj i)).Line)
    (e : ∀ {U : Base k} (i j) (f : U ⟶ C.obj i) (g : U ⟶ C.obj j)
      (_ : f ≫ C.j i = g ≫ C.j j),
      (act X f).lineMap (L i) = (act X g).lineMap (L j)) :
    ∃ M, ∀ i, (act X (C.j i)).lineMap M = L i := by
  let a i := act X (C.j i)
  let Frame (x : prod X T) (u : (prod X T).Rawˣ) :=
    ∃ i y, a i y = x ∧ (L i).RegAt y (unit (a i) u).val
  have ev {x u} : Frame x u → ∀ᶠ y in nhds x, Frame y u := by
    rintro ⟨i,y,rfl,h⟩
    rw [← (act X (C.j i)).isOpenEmbedding.map_nhds_eq, eventually_map]
    exact h.eventually.mono (fun _ hx => ⟨_,_,rfl,hx⟩)
  have cov (x) : ∃ u, Frame x u := by
    obtain ⟨i,hi⟩ := C.covers (snd X T x)
    obtain ⟨y,rfl⟩ := (mem_act ..).mpr hi
    obtain ⟨v,hv⟩ := (L i).exists_frame y
    obtain ⟨u,rfl⟩ := unit_surjective (act X (C.j i)) v
    exact ⟨_,_,_,rfl,hv⟩
  have compat {x u v} (h : Frame x u) (h' : Frame x v) :
      (1 : (prod X T).Line).RegAt x ((u⁻¹).val * v.val) := by
    obtain ⟨i,y,hy,hu⟩ := h
    obtain ⟨j,z,hz,hv⟩ := h'
    obtain ⟨n,⟨f,hf⟩,g,hg⟩ := ((C.eventually i ((mem_act ..).mp ⟨y,hy⟩)).and
      (C.eventually j ((mem_act ..).mp ⟨z,hz⟩))).exists
    obtain ⟨w,hw⟩ := (mem_act ..).mpr n.mem
    have aux (i) (y) (hy : a i y = x) (u) (hu : (L i).RegAt y (unit (a i) u).val)
        (f) (hf : f ≫ C.j i = n.j) :
        ((act X f).lineMap (L i)).RegAt w (unit (act X n.j) u).val := by
      have : act X f w = y := (act X (C.j i)).isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply,← act_comp,hf,hw]
        exact hy.symm)
      rw [← this] at hu
      rw [← hf,act_comp,unit_comp,unit_val]
      exact hu.pull _ _
    have r := aux i y hy u hu f hf
    have s := aux j z hz v hv g hg
    rw [e _ _ _ _ (hf.trans hg.symm)] at r
    rw [← hw, ← LineBundle.regAt_pull_iff,map_one,map_mul,← unit_val,map_inv]
    exact (r.frame_iff).mp s
  let A : LineBundle.Atlas (prod X T).𝒪 := ⟨Frame,ev,cov,compat⟩
  refine ⟨A.line, fun i => LineBundle.ext_frame fun y => ?_⟩
  obtain ⟨v,hv⟩ := (L i).exists_frame y
  obtain ⟨u,rfl⟩ := unit_surjective (act X (C.j i)) v
  exact ⟨_, (A.regAt_line ⟨i,y,rfl,hv⟩).pull _ _, hv⟩

end Cover

/-- Open subscheme. -/
def sub (W : T.left.Opens) : Base k := base (W.ι ≫ T.hom)

def incl (W : T.left.Opens) : sub W ⟶ T := Over.homMk W.ι rfl

instance (W : T.left.Opens) : IsOpenImmersion (incl W).left :=
  inferInstanceAs (IsOpenImmersion W.ι)

theorem range_incl (W : T.left.Opens) : Set.range (incl W).left = W := W.range_ι

theorem cancel_right {V : Base k} (f : U ⟶ T) [Mono f.left] {g h : V ⟶ U}
    (e : g ≫ f = h ≫ f) : g = h := by
  ext : 1
  apply (cancel_mono f.left).mp
  exact congrArg Over.Hom.left e

theorem range_le {V : Base k} {f : U ⟶ T} {g : V ⟶ U} {h}
    (e : g ≫ f = h) : Set.range h.left ⊆ Set.range f.left := by
  subst h
  rintro _ ⟨x,rfl⟩
  exact ⟨_,rfl⟩

namespace Cover
variable (C : Cover T)

def Compatible (s : ∀ i, Fam X (C.obj i)) : Prop :=
  ∀ {U : Base k} (i j) (f : U ⟶ C.obj i) (g : U ⟶ C.obj j),
    f ≫ C.j i = g ≫ C.j j → Fam.pull f (s i) = Fam.pull g (s j)

private theorem transition (L : ∀ i, (prod X (C.obj i)).Line)
    (h : ∀ i, Normalized z (L i)) (e : C.Compatible (fun i => Fam.ofLine (L i))) (i j) :
    ∃ u, ∀ {U : Base k} (p : U ⟶ T) (f g), f ≫ C.j i = p → g ≫ C.j j = p →
      Arrow z ((act X f).lineMap (L i)) ((act X g).lineMap (L j)) (unit (act X p) u) := by
  let W := (C.j i).left.opensRange ⊓ (C.j j).left.opensRange
  obtain ⟨a,ha⟩ := openLift (C.j i) (incl W) (by rw [range_incl]; exact fun _ h => h.1)
  obtain ⟨b,hb⟩ := openLift (C.j j) (incl W) (by rw [range_incl]; exact fun _ h => h.2)
  obtain ⟨v,hv⟩ := arrow_exists ((h i).pull a) ((h j).pull b) (e _ _ _ _ (ha.trans hb.symm))
  obtain ⟨u,rfl⟩ := unit_surjective (act X (incl W)) v
  use u
  intro U p f g hf hg
  obtain ⟨l,rfl⟩ := openLift (incl W) p (by
    rw [range_incl]; exact fun _ h => ⟨range_le hf h,range_le hg h⟩)
  have : f = l ≫ a := cancel_right (C.j i) (by rw [hf,Category.assoc,ha])
  have : g = l ≫ b := cancel_right (C.j j) (by rw [hg,Category.assoc,hb])
  subst f g
  rw [act_comp,act_comp,act_comp,line_comp,line_comp,unit_comp]
  exact hv.pull l

/-- Existence by normalized transitions. Ordinary unit cocycles would require
descent; the *raw* units form a flabby sheaf, so adjusting frames we get
strictly matching lines. -/
theorem glue [IsProjective X.π] [IsIntegral (Fiber X)] (z : Point X)
    (s : ∀ i, Fam X (C.obj i)) (e : C.Compatible s) :
    ∃ x, ∀ i, Fam.pull (C.j i) x = s i := by
  choose L h hL using fun i => Fam.rep_norm (s i) z
  choose u hu using C.transition L h (by simp only [hL]; exact e)
  let v i := patch (u i) C.index
  have cocycle (i j) (x) (hi : snd X T x ∈ Set.range (C.j i).left)
      (hj : snd X T x ∈ Set.range (C.j j).left) :
      (v i).val x = (v j * u i j).val x := by
    obtain ⟨n,⟨a,ha⟩,⟨b,hb⟩,c,hc⟩ := ((C.eventually i hi).and ((C.eventually j hj).and
      (C.eventually (C.index x) (C.covers _).choose_spec))).exists
    have eq := (hu _ _ _ _ _ ha hc).uniq
      ((hu _ _ _ _ _ ha hb).trans (hu _ _ _ _ _ hb hc))
    rw [← map_mul,unit_eq] at eq
    exact eq x ((mem_act ..).mpr n.mem)
  let R i := (prod X (C.obj i)).principalLine (unit (act X (C.j i)) (v i)) * L i
  have fit {U : Base k} (i j) (f : U ⟶ C.obj i) (g : U ⟶ C.obj j)
      (e : f ≫ C.j i = g ≫ C.j j) :
      (act X f).lineMap (R i) = (act X g).lineMap (R j) := by
    have un : unit (act X (g ≫ C.j j)) (v i) = unit (act X (g ≫ C.j j)) (v j * u i j) := by
      apply Units.ext
      funext y
      rw [unit_val,unit_val,Scheme.Hom.rawMap_apply,Scheme.Hom.rawMap_apply]
      have hy := (mem_act ..).mp (Set.mem_range_self (f:=act X (g ≫ C.j j)) y)
      rw [cocycle i j _ (range_le e hy) (range_le rfl hy)]
    dsimp only [R]
    rw [map_mul,map_mul,← principal_unit (act X f),← principal_unit (act X g),
      ← unit_comp,← act_comp,← unit_comp,← act_comp,e,un,map_mul,map_mul,mul_assoc,
      (hu _ _ _ _ _ e rfl).eqn]
  obtain ⟨M,hM⟩ := C.glue_line R fit
  refine ⟨Fam.ofLine M, fun i => ?_⟩
  rw [Fam.pull_ofLine,hM,← hL]
  exact (Fam.of_iso (LineBundle.isomorphic_iff.mpr ⟨_,rfl⟩)).symm

end Cover

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
