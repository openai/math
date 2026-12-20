module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Monomials
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ProZero
public import OAI.NumberTheory.Transcendence.Geo.QC.Plane

/-!
# Chart geometry

Evaluate the degree-zero monomial algebra `R s` on total spaces, and
recover the original points. Consequently, for a closed subscheme of
the total space, this restricts to a closed immersion of the chart
into Spec of the monomial algebra.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
namespace Kit

variable (k : Kit)

open CategoryTheory AlgebraicGeometry Limits

abbrev P := Sp k.O ⨯ PSpace k.ι
abbrev o1 := PSpace.relO1 (Sp k.O) k.ι
abbrev Ambient := Tot (fun j => k.o1 ^ k.d j)

namespace Ambient

variable {k} (B : k.Ambient)

def π0 : B.space ⟶ Sp k.O := B.π ≫ prod.fst
def π1 : B.space ⟶ PSpace k.ι := B.π ≫ prod.snd
def x (i) := B.π1.rawMap (PSpace.X i)

def z : k.Var → B.space.Raw := Sum.elim B.x B.coord

lemma reg_z (v) : (B.π.lineMap k.o1 ^ k.w v).Reg (B.z v) := by
  cases v with
  | inl i =>
    change (_ ^ (1 : ℕ) : B.space.Line).Reg (B.x i)
    rw [pow_one,PSpace.lineMap_relO1]
    exact (PSpace.reg_X i).pull B.π1
  | inr j => rw [← map_pow]; exact B.reg j

variable {T T' : Scheme.{0}} (f : T ⟶ B.space)

lemma x_comp (i) : f.rawMap (B.x i) = (f ≫ B.π1).rawMap (PSpace.X i) := by
  rw [Scheme.Hom.comp_rawMap]; rfl

/-- `f` has normalized coordinates `v` for anchor index `i`. -/
structure Shows (i : k.ι) (v : k.Var → T.Raw) : Prop where
  unit : IsUnit (f.rawMap (B.x i))
  coord (a) : f.rawMap (B.z a) = v a * f.rawMap (B.x i) ^ k.w a

variable {B f} {i : k.ι} {v : k.Var → T.Raw}

lemma Shows.comp (h : B.Shows f i v) (p : T' ⟶ T) :
    B.Shows (p ≫ f) i (fun a => p.rawMap (v a)) where
  unit := by rw [Scheme.Hom.comp_rawMap]; exact h.unit.map p.rawMap
  coord a := by
    rw [Scheme.Hom.comp_rawMap,RingHom.comp_apply,h.coord,map_mul,map_pow]; rfl

lemma Shows.coords (h : B.Shows f i v) :
    PSpace.HasCoords (f ≫ B.π1) (fun j => v (.inl j)) := by
  obtain ⟨u,e⟩ := h.unit
  refine ⟨u⁻¹,fun j => ?_⟩
  rw [← x_comp]
  have e' : f.rawMap (B.x j) = _ * f.rawMap (B.x i) ^ 1 := h.coord (.inl j)
  rw [e',pow_one,← e,mul_comm (v _),← mul_assoc, u.inv_mul,one_mul]

lemma Shows.ext {g : T ⟶ B.space} (h : B.Shows f i v) (h' : B.Shows g i v)
    (base : f ≫ B.π0 = g ≫ B.π0) : f = g := by
  have eq := h.coords.unique h'.coords
  refine B.hom_ext (prod.hom_ext (by rw [Category.assoc,Category.assoc]; exact base)
    (by rw [Category.assoc,Category.assoc]; exact eq)) (fun j => ?_)
  change f.rawMap (B.z (.inr j)) = g.rawMap (B.z (.inr j))
  rw [h.coord,h'.coord,x_comp,x_comp,eq]

variable (B)

lemma shows_exists (p : T ⟶ Sp k.O) (reg : ∀ a x, T.RegAt x (v a))
    (one : v (.inl i) = 1) :
    ∃ g, B.Shows g i v ∧ g ≫ B.π0 = p := by
  have gen : (1 : T.Line).Generates (fun j => v (.inl j)) :=
    ⟨fun j x => (reg _ x).line, fun x => ⟨i,by rw [one]; exact isUnit_one⟩⟩
  let u := gen.hasCoords.unit
  have key (j) : u.val * gen.hom.rawMap (PSpace.X j) = v (.inl j) :=
    gen.hasCoords.unit_mul j
  let a := gen.hom.rawMap (PSpace.X i)
  have e : u.val * a = 1 := (key i).trans one
  obtain ⟨g,hg,q⟩ := B.universal (prod.lift p gen.hom)
    (fun j => v (.inr j) * a ^ k.d j)
    (fun j => by
      rw [map_pow,PSpace.prod_lift_lineMap_relO1]
      exact (((PSpace.reg_X i).pull gen.hom).pow _).left_mul' (reg _))

  have π : g ≫ B.π1 = gen.hom := by rw [π1,← Category.assoc,hg,prod.lift_snd]
  have X : g.rawMap (B.x i) = a := by rw [x_comp,π]
  refine ⟨g,⟨by rw [X]; exact isUnit_iff_exists_inv'.mpr ⟨_,e⟩,?_⟩,
    by rw [π0,← Category.assoc,hg,prod.lift_fst]⟩
  intro t
  rw [X]
  cases t with
  | inl j =>
    change g.rawMap (B.x j) = _ * a ^ 1
    rw [x_comp,π,pow_one,← key,mul_comm u.val, mul_assoc,e,mul_one]
  | inr j => exact q j

open QC

lemma reg_ipow {L : T.Line} {z : T.Raw} {d : ℤ}
    (hz : L.Reg z) (h : 0 ≤ d ∨ IsUnit z) : (L ^ d).Reg (ipow z d) := by
  rcases h with h|⟨u,rfl⟩
  · lift d to ℕ using h; rw [ipow_nat,zpow_natCast]; exact hz.pow _
  rw [ipow_unit]; exact hz.zpow _

variable (f)

def chart (i : k.ι) : B.space.Opens :=
  B.π1 ⁻¹ᵁ PSpace.chart i

def region (s : Finset k.ι) : B.space.Opens := QC.Cech.inter B.chart s

lemma coords :
    PSpace.HasCoords (f ≫ B.π1) (fun i => f.rawMap (B.x i)) :=
  ⟨1,fun i => by rw [Units.val_one,one_mul,← x_comp]⟩

lemma mem_chart (i) (x : T) :
    f x ∈ B.chart i ↔ IsUnit (f.rawMap (B.x i) x) :=
  (B.coords f).mem_chart i x

def In (s : Face k.ι) : Prop := ∀ x : T, f x ∈ B.region s.val

def pullZ (a : k.Var) := f.rawMap (B.z a)

variable {B f} {s t : Face k.ι}

namespace In

lemma unit (h : B.In f s) (i) (m : i ∈ s.val) : IsUnit (f.rawMap (B.x i)) :=
  Pi.isUnit_iff.mpr fun x => (B.mem_chart f i x).mp ((Cech.mem_inter _).mp (h x) i m)

lemma unit_z (h : B.In f s) {a} (o : k.Open s a) : IsUnit (B.pullZ f a) := by
  obtain ⟨i,m,rfl⟩ := o; exact h.unit i m

lemma ready (h : B.In f s) (m : k.M s) (a) : 0 ≤ m.val a ∨ IsUnit (B.pullZ f a) := by
  by_cases o : k.Open s a
  · exact .inr (h.unit_z o)
  · exact .inl (m.property.1 a o)

lemma reg (h : B.In f s) (m : k.M s) :
    (1 : T.Line).Reg (mon (B.pullZ f) m.val) := by
  let L := f.lineMap (B.π.lineMap k.o1)

  have e : ∏ a, L ^ ((k.w a : ℤ) * m.val a) = 1 :=
    (prod_zpow_sum ..).trans <| Eq.trans (congrArg _ (show ∑ a, (k.w a : ℤ) * m.val a = 0 from m.property.2)) (zpow_zero L)
  rw [← e]
  apply LineBundle.reg_prod
  intro a _
  rw [zpow_mul,zpow_natCast]
  apply reg_ipow _ (h.ready m a)
  unfold L; rw [← map_pow]
  exact (B.reg_z a).pull f

lemma mon_add_pos (h : B.In f s) {x y : k.Pow}
    (hx : x ∈ k.pos s) (hy : y ∈ k.pos s) :
    mon (B.pullZ f) (x+y) = mon (B.pullZ f) x * mon (B.pullZ f) y :=
  mon_add _ _ _ (fun a => by
    by_cases o : k.Open s a
    · exact .inr (h.unit_z o)
    · exact .inl ⟨hx a o,hy a o⟩)

lemma norm_eq (h : B.In f s) (a) :
    f.rawMap (B.z a) =
    mon (B.pullZ f) (k.norm s a).val * f.rawMap (B.x (anchor s)) ^ k.w a := by
  have eq : (k.norm s a).val + k.w a • k.ex (anchor s) = k.e a :=
    sub_add_cancel ..
  have e := h.mon_add_pos (k.norm s a).property.1
    ((k.pos s).nsmul_mem (k.e_pos s (.inl (anchor s))) (k.w a))
  rw [eq,Kit.e,mon_single,ipow_one,
    show k.w a • k.e (.inl (anchor s)) = Pi.single _ (k.w a : ℤ) from
      (show _ = (Pi.single (.inl (anchor s)) (k.w a : ℤ) : k.Pow) by
        funext v; simp [Kit.e,Pi.single_apply]),
    mon_single,ipow_nat] at e
  exact e

lemma eval_exists (h : B.In f s) :
    ∃ q : T ⟶ Sp (k.R s),
      (∀ a, q.spCoord (k.τ s a) = (f ≫ B.π0).spCoord a) ∧
      (∀ m : k.M s, q.spCoord (k.mono m) = mon (B.pullZ f) m.val) := by
  let r := k.liftAlgebra (f ≫ B.π0).spCoord (fun m : k.M s => mon (B.pullZ f) m.val)
    (show mon _ 0 = _ from by simp [mon])
    (fun m n => h.mon_add_pos m.property.1 n.property.1)
  have cm (a) : r (k.τ s a) = (f ≫ B.π0).spCoord a := k.lift_base ..
  have mm (m : k.M s) : r (k.mono m) = mon (B.pullZ f) m.val := k.lift_mono ..
  have good (x) (y : T) : T.RegAt y (r x) := by
    induction x using AddMonoidAlgebra.induction_on with
    | of m =>
      change T.RegAt y (r (k.mono m))
      rw [mm]; exact (h.reg m y).scheme
    | add _ _ a b => rw [map_add]; exact a.add b
    | smul _ _ a =>
      rw [Algebra.smul_def,map_mul,cm]
      exact ((f ≫ B.π0).regAt_spCoord ..).mul a
  obtain ⟨q,e⟩ := Scheme.Hom.exists_spCoord r (fun x y _ => good x y)
  exact ⟨q,fun a => by rw [e,cm],fun m => by rw [e,mm]⟩

def eval (h : B.In f s) := h.eval_exists.choose

lemma base (h : B.In f s) (a) :
    h.eval.spCoord (k.τ s a) = (f ≫ B.π0).spCoord a :=
  h.eval_exists.choose_spec.1 a

lemma mono (h : B.In f s) (m : k.M s) :
    h.eval.spCoord (k.mono m) = mon (B.pullZ f) m.val :=
  h.eval_exists.choose_spec.2 m

lemma eval_π (h : B.In f s) : h.eval ≫ Sp.map (k.τ s) = f ≫ B.π0 :=
  Scheme.Hom.ext_spCoord _ _ (fun a => by rw [Scheme.Hom.spCoord_comp_map,h.base])

lemma ratio (h : B.In f s) (i) :
    f.rawMap (B.x i) =
      h.eval.spCoord (k.ratio s i) * f.rawMap (B.x (anchor s)) := by
  have e : _ = _ * _ ^ 1 := h.norm_eq (.inl i)
  rw [pow_one,← h.mono] at e
  exact e

lemma ratio_unit (h : B.In f s) (i) (x : T) :
    IsUnit (h.eval.spCoord (k.ratio s i) x) ↔ f x ∈ B.chart i := by
  rw [B.mem_chart f i x,h.ratio i,Pi.mul_apply,IsUnit.mul_iff,and_iff_left
    (Pi.isUnit_iff.mp (h.unit _ (anchor_mem s)) x)]

end In

variable (B)

lemma recover (s) :
    ∃ g : Sp (k.R s) ⟶ B.space,
      B.In g s ∧ ∀ {T : Scheme.{0}} {f : T ⟶ B.space}
        (h : B.In f s), h.eval ≫ g = f := by
  let v a := Scheme.Hom.spCoord (𝟙 (Sp (k.R s))) (k.mono (k.norm s a))
  have e (i) : v (.inl i) = Scheme.Hom.spCoord (𝟙 (Sp (k.R s))) (k.ratio s i) := rfl
  obtain ⟨g,showing,base⟩ := B.shows_exists (v := v) (i := anchor s) (Sp.map (k.τ s))
    (fun _ => Scheme.Hom.regAt_spCoord (𝟙 (Sp (k.R s))) _)
    (by rw [e,ratio_anchor,map_one])
  refine ⟨g,fun x => (Cech.mem_inter _).mpr (fun i m => ?_),?_⟩
  · apply (showing.coords.mem_chart i x).mpr
    rw [e]
    exact Pi.isUnit_iff.mp ((k.ratio_unit m).map _) x
  intro T f h
  refine (showing.comp h.eval).ext ⟨h.unit _ (anchor_mem s),fun a => ?_⟩
    (by rw [Category.assoc,base,h.eval_π])
  have eq : h.eval.rawMap (v a) = mon (B.pullZ f) (k.norm s a).val := by
    unfold v; rw [← Scheme.Hom.comp_spCoord,Category.comp_id,h.mono]
  rw [eq]; exact h.norm_eq a

variable {B}

lemma closed_eval [IsClosedImmersion f] (U : T.Opens)
    (e : U = f ⁻¹ᵁ B.region s.val)
    (h : B.In (U.ι ≫ f) s) : IsClosedImmersion h.eval := by
  subst U
  obtain ⟨g,hg,r⟩ := B.recover s
  let V := B.region s.val
  let l := IsOpenImmersion.lift V.ι g (by rw [V.range_ι]; exact Set.range_subset_iff.mpr hg)
  have factor : h.eval ≫ l = f ∣_ V := by
    rw [← cancel_mono V.ι,Category.assoc,IsOpenImmersion.lift_fac,morphismRestrict_ι]
    exact r h
  have : IsClosedImmersion (h.eval ≫ l) := by rw [factor]; infer_instance
  exact IsClosedImmersion.of_comp _ l

variable {g : T' ⟶ B.space}

lemma In.nat (h : B.In f s) (l : B.In g t) (a : s ≤ t)
    (p : T' ⟶ T) (e : p ≫ f = g) :
    p ≫ h.eval = l.eval ≫ Sp.map (k.r a) := by
  apply Scheme.Hom.ext_spCoord
  apply RingHom.congr_fun; apply k.ring_ext
  · intro m
    rw [Scheme.Hom.comp_spCoord,Scheme.Hom.spCoord_comp_map,h.mono,
      k.r_mono,l.mono,map_mon _ _ _ (h.ready m)]
    have : p.rawMap ∘ B.pullZ f = B.pullZ g := by
      rw [← e]; funext; rw [pullZ,Scheme.Hom.comp_rawMap]; rfl
    rw [this]; rfl
  · intro x
    rw [Scheme.Hom.comp_spCoord,Scheme.Hom.spCoord_comp_map,h.base,k.r_base,l.base,
      ← Scheme.Hom.comp_spCoord,← Category.assoc,e]

def σ (B : k.Ambient) (c : k.O) : B.space ⟶ B.space :=
  B.scale (Scheme.Hom.spCoord prod.fst c) (fun x => (Scheme.Hom.regAt_spCoord _ _ x).line)

lemma σ_π0 (c : k.O) : B.σ c ≫ B.π0 = B.π0 := by erw [σ,π0,B.scale_π_assoc]
lemma σ_π1 (c : k.O) : B.σ c ≫ B.π1 = B.π1 := by erw [σ,π1,B.scale_π_assoc]

lemma σ_chart (c : k.O) (i) : B.σ c ⁻¹ᵁ B.chart i = B.chart i := by
  rw [chart,← Scheme.Hom.comp_preimage,σ_π1]

lemma σ_base (c : k.O) (i) :
    B.pullZ (g ≫ B.σ c) (.inl i) = B.pullZ g (.inl i) := by
  simp only [pullZ,z,Sum.elim_inl,x_comp,Category.assoc,σ_π1]

lemma σ_fiber (c : k.O) (j) :
    B.pullZ (g ≫ B.σ c) (.inr j) =
      (g ≫ B.π0).spCoord c * B.pullZ g (.inr j) := by
  simp only [pullZ,z,Sum.elim_inr,Scheme.Hom.comp_rawMap,RingHom.comp_apply,σ]
  erw [B.scale_coord, map_mul]
  rw [Scheme.Hom.comp_spCoord g B.π0, π0, Scheme.Hom.comp_spCoord B.π]

lemma σ_mon (c : k.O) (m : k.M s) :
    mon (B.pullZ (g ≫ B.σ c)) m.val =
    (g ≫ B.π0).spCoord c ^ k.wt m * mon (B.pullZ g) m.val := by
  have f (j) : ipow (B.pullZ (g ≫ B.σ c) (.inr j)) (m.val (.inr j)) =
      (g ≫ B.π0).spCoord c ^ (m.val (.inr j)).toNat *
        ipow (B.pullZ g (.inr j)) (m.val (.inr j)) := by
    rw [← Int.toNat_of_nonneg (k.right_pos m.property.1 j),ipow_nat,ipow_nat,
      σ_fiber,mul_pow,Int.toNat_natCast]
  rw [mon,mon,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp_rw [σ_base,f]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  exact mul_left_comm ..

lemma In.scale (h : B.In f s) (l : B.In g s)
    (p : T' ⟶ T) (c : k.O) (e : p ≫ f = g ≫ B.σ c) :
    p ≫ h.eval = l.eval ≫ Sp.map (k.scale c s) := by
  apply Scheme.Hom.ext_spCoord
  apply RingHom.congr_fun
  apply k.ring_ext
  · intro m
    rw [Scheme.Hom.comp_spCoord,Scheme.Hom.spCoord_comp_map,h.mono,k.scale_mono,
      map_mul,l.base,l.mono,map_pow,map_mon _ _ _ (h.ready m)]
    have : p.rawMap ∘ B.pullZ f = B.pullZ (g ≫ B.σ c) := by
      rw [← e]; funext; rw [pullZ,Scheme.Hom.comp_rawMap]; rfl
    rw [this,σ_mon]

  · intro x
    rw [Scheme.Hom.comp_spCoord,Scheme.Hom.spCoord_comp_map,h.base,k.scale_base,l.base,
      ← Scheme.Hom.comp_spCoord,← Category.assoc,e,Category.assoc,σ_π0]

end Ambient

end Kit
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
