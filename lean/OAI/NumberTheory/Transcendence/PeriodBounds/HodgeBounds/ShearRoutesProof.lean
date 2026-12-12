module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LiftedRoutes
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutesProof

/-!
# Itineraries giving a full-rank shear (*Arithmetic estimates* H/K)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Filter _root_.Topology Matrix

section
variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}

theorem Bell.Spans.every {I : Type} {B : Bell P I} (h : B.Spans)
    (hp : P.Punctured) (x : P.Y) : B.SpansAt x := by
  let t := P.base x
  obtain ⟨p, hp⟩ := (hp.path t).joinedIn (P.z x) (P.mem x) _ (P.aux_mem t)
  let a : C(unitInterval, P.dom) := ⟨fun s => ⟨(t,p s), hp s⟩, by fun_prop⟩
  obtain ⟨f,hf,h0⟩ := P.cover.exists_path_lifts a x
    (Subtype.ext (Prod.ext rfl p.source))
  have hc (s) : P.co (f s) = (t,p s) := congrArg Subtype.val (congrFun hf s)
  have hb (s) : P.base (f s) = P.base x := (Prod.mk.inj (hc s)).1
  have j : JoinedIn (P.fiber (P.base x)) x (f 1) := ⟨⟨f,h0,rfl⟩, hb⟩
  have hl : f 1 ∈ P.landing := by
    change _ = P.aux (P.base _)
    rw [hb]
    exact (Prod.mk.inj (hc 1)).2.trans p.target
  have hy := h (f 1) hl
  unfold Bell.SpansAt at *
  rw [hb] at hy
  refine top_unique (hy.ge.trans (Submodule.span_mono ?_))
  rintro v ⟨z,hz,j',hv⟩
  exact ⟨z,hz,j.trans j',hv⟩

end

section
variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {Z : Type} {f : P.Y → Z → ℂ} {x : P.Y}

def Abides {Y : Type} [TopologicalSpace Y] (R : Y → Y → Prop) : Prop :=
  ∀ ⦃u v⦄, R u v → ∀ᶠ z in 𝓝 (u,v), R z.1 z.2

lemma stride_abides : Abides (Stride P.co) := fun _ _ h => h.local

variable {R : P.Y → P.Y → Prop}

namespace Stem
variable {s : Stem Z}
lemma Run.moving (a : Abides R) (hf : ∀ w, Continuous (f · w))
    (r : s.Run (f x) x) (hr : r.By R) {G : P.Y → Prop} (hg : ∀ᶠ y in 𝓝 r.target, G y) :
    ∀ᶠ z in 𝓝 x, ∃ r' : s.Run (f z) z, r'.By R ∧ G r'.target := by
  have each (i) : ∃ n : P.Y → P.Y, Tendsto n (𝓝 x) (𝓝 (r.node i)) ∧
      (∀ᶠ z in 𝓝 x, P.co (n z) =
        (P.base z, Stop.read (f z) (P.z z) (P.aux (P.base z)) (s.stop i))) ∧
      (i = 0 → n = id) := by
    rcases eq_or_ne i 0 with rfl | hi
    · refine ⟨id, by rw [r.source]; exact tendsto_id, ?_, fun _ => rfl⟩
      rw [s.start]; exact .of_forall fun _ => rfl
    obtain ⟨e, he, h⟩ := P.local_co (r.node i)
    let g := fun z => (P.base z, Stop.read (f z) (P.z z) (P.aux (P.base z)) (s.stop i))
    have hc : Continuous g := by
      refine P.continuous_base.prodMk ?_
      cases s.stop i
      · exact P.continuous_z
      · exact P.aux_cont.comp P.continuous_base
      · exact hf _
    have ht : Tendsto g (𝓝 x) (𝓝 (e (r.node i))) := by
      rw [← h, P.co_eq, r.over, r.coord]
      exact hc.tendsto x
    refine ⟨e.symm ∘ g, ?_, ?_, fun eq => (hi eq).elim⟩
    · have hs := (e.symm.continuousAt (e.map_source he)).tendsto.comp ht
      rw [e.left_inv he] at hs; exact hs
    · rw [h]
      filter_upwards [ht.eventually (e.open_target.mem_nhds (e.map_source he))] with z hz
      exact e.right_inv hz
  choose n ht hn hn0 using each
  have short (i : Fin s.n) :
      ∀ᶠ z in 𝓝 x, R (n i.castSucc z) (n i.succ z) :=
    ((ht _).prodMk_nhds (ht _)).eventually (a (hr i))
  filter_upwards [eventually_all.mpr hn, eventually_all.mpr short, (ht _).eventually hg] with z h1 h2 h3
  exact ⟨⟨fun i => n i z, congrFun (hn0 _ rfl) z, fun i => (Prod.mk.inj (show (_,_) = _ from h1 i)).1,
    fun i => congrArg Prod.snd (h1 i)⟩, h2, h3⟩

end Stem
variable {I : Type} [Fintype I] [DecidableEq I] {B : Bell P I}

theorem ShearRoutes.By.moving (a : Abides R) (hf : ∀ w, Continuous (f · w))
    {c : ShearRoutes B Z} (h : c.By R (f x) x) :
    ∀ᶠ z in 𝓝 x, c.By R (f z) z := by
  refine eventually_all.mpr (fun i => ?_)
  obtain ⟨r,s,e⟩ := h i
  have q := r.moving a hf s (B.local_note (c.name i) r.target r.lands)
  filter_upwards [q] with z hz
  obtain ⟨v,s',e'⟩ := hz
  exact ⟨v,s',(e' v.lands).trans e⟩

end

namespace Stem

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
variable {Z : Type} (s : Stem Z)

variable {s} {f : Z → ℂ} {x : P.Y}

lemma Run.persist (r : s.Run f x) (hr : r.Short) {G : P.Y → Prop} (hg : ∀ᶠ y in 𝓝 r.target, G y) :
    ∀ᶠ z in 𝓝 x, ∃ r' : s.Run f z, r'.Short ∧ G r'.target := by
  exact Run.moving (f := fun _ => f) stride_abides (fun _ => continuous_const) r hr hg

lemma exists_run_close {y : P.Y} (fd : DenseRange f) (hy : y ∈ P.landing)
    (γ : Path x y) (h : ∀ s, P.base (γ s) = P.base x) {ε} (he : 0 < ε) :
    ∃ (s : Stem Z) (r : s.Run f x), s.Clean ∧ r.target = y ∧ r.Short ∧
      PathMesh (fun s => P.z (γ s)) ε (fun k => P.z (r.node k)) := by
  obtain ⟨n,hn,v,h0,hl,hb,hd,hs,echo⟩ := strides_close P.local_co fd γ h he
  have nz : Fin.last n ≠ 0 := fun h => by
    have : n = 0 := congrArg Fin.val h
    omega
  have each (i) : ∃ b : Stop Z, (i=0 → b = .start) ∧ (i=Fin.last n → b = .aux) ∧
      (i ≠ 0 → i ≠ Fin.last n → ∃ z, b = .mid z) ∧
      P.z (v i) = Stop.read f (P.z x) (P.aux (P.base x)) b := by
    rcases eq_or_ne i 0 with rfl|hi
    · exact ⟨.start, by simp [nz.symm, h0, Stop.read]⟩
    rcases eq_or_ne i (Fin.last n) with rfl|hi'
    · refine ⟨.aux, (fun e => (hi e).elim), (fun _ => rfl),
        (fun _ h => (h rfl).elim), ?_⟩
      change _ = P.aux _
      rw [← hb (Fin.last n), hl]
      exact hy
    obtain ⟨z,hz⟩ := hd i hi hi'
    exact ⟨.mid z, (fun e => (hi e).elim), (fun e => (hi' e).elim), fun _ _ => ⟨_, rfl⟩, hz.symm⟩
  choose b h1 h2 h3 h4 using each
  exact ⟨⟨_, b, h1 _ rfl, h2 _ rfl⟩, ⟨v,h0,hb,h4⟩, ⟨hn,h3⟩,hl,hs,echo⟩

lemma exists_run {y : P.Y} (fd : DenseRange f) (hy : y ∈ P.landing)
    (j : JoinedIn (P.fiber (P.base x)) x y) :
    ∃ (s : Stem Z) (r : s.Run f x), r.target = y ∧ r.Short := by
  obtain ⟨γ,h⟩ := j
  obtain ⟨s,r,_,t,hr,_⟩ := exists_run_close fd hy γ h zero_lt_one
  exact ⟨s,r,t,hr⟩

end Stem

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {I : Type} [Fintype I] [DecidableEq I]

namespace ShearRoutes
variable {B : Bell P I} {Z : Type} {f : Z → ℂ} {x : P.Y}

theorem Sings.persist {c : ShearRoutes B Z} (h : c.Sings f x) :
    ∀ᶠ z in 𝓝 x, c.Sings f z := by
  exact By.moving stride_abides (f := fun _ => f) (fun _ => continuous_const) h

theorem exists_design (hx : B.SpansAt x) :
    Nonempty (PathDesign B x) := by
  have basil (S : Set (I → ℚ)) (hs : Submodule.span ℚ S = ⊤) :
      ∃ v : I → I → ℚ, LinearIndependent ℚ v ∧ ∀ i, v i ∈ S := by
    obtain ⟨b,hb,he,li⟩ := exists_linearIndependent ℚ S
    let β := Module.Basis.mk li (by rw [Subtype.range_val,he,hs])
    let e := (Pi.basisFun ℚ I).indexEquiv β
    exact ⟨Subtype.val ∘ e, li.comp e e.injective, fun i => hb (e i).2⟩
  obtain ⟨v,hv,h⟩ := basil _ hx
  choose y hy j a ha using h
  choose γ inside using j
  let M := Matrix.of fun k i => B.note (a i) (y i) k
  have det : M.det ≠ 0 := by
    have e : ((Int.castRingHom ℚ).mapMatrix M).col = v := by
      funext i; rw [ha]; rfl
    rw [← e, linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det,
      ← RingHom.map_det] at hv
    intro hm
    exact hv.ne_zero (by rw [hm, map_zero])
  exact ⟨⟨y,hy,γ,inside,a,M,fun _ => rfl,det⟩⟩

theorem exists_follows (fd : DenseRange f) (d : PathDesign B x) {ε} (he : 0 < ε) :
    ∃ c : ShearRoutes B Z, c.Follows f d ε := by
  choose s r cl t b e using fun i => Stem.exists_run_close fd (d.lands i) (d.path i) (d.inside i) he
  exact ⟨⟨s,d.name,d.mat,d.det⟩,cl,rfl,rfl,fun i => ⟨r i,t i,b i,e i⟩⟩

theorem exists_sings (fd : DenseRange f) (hx : B.SpansAt x) :
    ∃ c : ShearRoutes B Z, c.Sings f x := by
  obtain ⟨d⟩ := exists_design hx
  obtain ⟨c,h⟩ := exists_follows fd d zero_lt_one
  exact ⟨c,h.sings⟩

end ShearRoutes

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
