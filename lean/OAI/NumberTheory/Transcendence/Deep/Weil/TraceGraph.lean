module

public import OAI.NumberTheory.Transcendence.Deep.Weil.TraceSetup
public import OAI.NumberTheory.Transcendence.Deep.Weil.TraceAlgebra

/-!
# The trace formula by blowups

With the two blowups at diagonal and fixed points, construct the graph
lifts and their agreement with constant graphs on exceptional fibers.
This completes the configuration `TraceData`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Trace

open Scheme Scheme.IdealSheafData
open Ideal.Quotient renaming mk → qmk

variable {S : Setting} {X : SchFT S.O}

def diag (X : SchFT S.O) : X ⟶ X.prod X := SFT.pair (𝟙 X) (𝟙 X)

lemma diag_l (X : SchFT S.O) : diag X ≫ X.fst X = 𝟙 _ := SFT.pair_fst ..

lemma diag_r (X : SchFT S.O) : diag X ≫ X.snd X = 𝟙 _ := SFT.pair_snd ..

instance : IsClosedImmersion (diag X).hom := split_closed _ _ (diag_l X)

def I (X : SchFT S.O) := (red (diag X)).hom.ker

def graph (f : SpecEnd X) : special X ⟶ special (X.prod X) :=
  specPair (𝟙 _) f

lemma graph_l (f : SpecEnd X) : graph f ≫ red (X.fst X) = 𝟙 _ := pair_fst ..

lemma graph_r (f : SpecEnd X) : graph f ≫ red (X.snd X) = f := pair_snd ..

variable {R : Type} [CommRing R] {s : (Sp S.k).pt R}

lemma prod_ext {x y : (special (X.prod X)).pt s}
    (hl : (red (X.fst X)).pt x = (red (X.fst X)).pt y)
    (hr : (red (X.snd X)).pt x = (red (X.snd X)).pt y) : x = y :=
  Subtype.ext ((spec_prod_pb X X).pt_ext (congrArg Subtype.val hl) (congrArg Subtype.val hr))

lemma eval_zero (f : SpecEnd X) (x : (special X).pt s) :
    (I X).eval ((graph f).pt x).val = ⊥ ↔ f.pt x = x := by
  rw [I, eval_eq_bot_iff_range]
  constructor
  · rintro ⟨y,hy⟩
    have hl := congrArg (red (X.fst X)).pt hy
    have hr := congrArg (red (X.snd X)).pt hy
    rw [← SFT.pt_comp, ← red_comp, diag_l, red_id, SFT.pt_id, ← SFT.pt_comp, graph_l, SFT.pt_id] at hl
    rw [← SFT.pt_comp, ← red_comp, diag_r, red_id, SFT.pt_id, ← SFT.pt_comp, graph_r] at hr
    exact hr.symm.trans hl
  · intro hx
    refine ⟨x, prod_ext ?_ ?_⟩
    · rw [← SFT.pt_comp, ← red_comp, diag_l, red_id, ← SFT.pt_comp, graph_l]
    · rw [← SFT.pt_comp, ← red_comp, diag_r, red_id, ← SFT.pt_comp, graph_r, hx, SFT.pt_id]

lemma eval_le {Y : SchFT S.k} (M : Y.X.IdealSheafData) (x : Y.pt s) (J : Ideal R) :
    M.eval x.val ≤ J ↔ M.eval (x.map (qmk J)).val = ⊥ := by
  change _ ↔ M.eval (x.val.map _) = ⊥
  rw [eval_map, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

lemma eval_graph_le (f : SpecEnd X) (x : (special X).pt s) (J : Ideal R) :
    (I X).eval ((graph f).pt x).val ≤ J ↔
      f.pt (x.map (qmk J)) = x.map (qmk J) := by
  rw [eval_le, ← SFT.Hom.pt_map, eval_zero]

variable {ι : Type} {v : ι → Pts X} (N : PointCenter v)

def slice (i : ι) : S.bot ⟶ X := N.sec i ≫ N.n

instance (i : ι) : IsClosedImmersion (slice N i).hom := section_closed _

lemma slice_act (i : ι) (x : Pts S.bot) :
    act (red (slice N i)) x = v i := by
  rw [act_red, Subsingleton.elim x (closedPt S)]
  exact N.lift i

variable [Smooth X.π]

lemma eval_konst (i : ι) (x : (special X).pt s) :
    (I X).eval ((graph (konst X (v i))).pt x).val =
      (red (slice N i)).hom.ker.eval x.val := by
  apply eq_of_forall_ge_iff
  intro J
  rw [eval_graph_le, eval_le, eval_eq_bot_iff_range]
  generalize x.map (qmk J) = y
  have fac : konst X (v i) = red X.toBase ≫ red (slice N i) :=
    spec_ext fun _ => by rw [act_konst, act_comp, slice_act]
  rw [fac, SFT.pt_comp]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨z,rfl⟩
    rw [← SFT.pt_comp (red (slice N i)), ← red_comp,
      Subsingleton.elim (slice N i ≫ X.toBase) (𝟙 _), red_id, SFT.pt_id]

private lemma stalk_comp_open {A B C : Scheme.{0}} (u : A ⟶ B) (j : B ⟶ C)
    [IsOpenImmersion u] [IsClosedImmersion j] [IsClosedImmersion (u ≫ j)]
    (a : A) :
    (u ≫ j).ker.stalk ((u ≫ j) a) = j.ker.stalk ((u ≫ j) a) := by
  rw [Hom.stalk_ker, Hom.comp_mapOs]
  have h : Function.Bijective (u.mapOs a) := ConcreteCategory.bijective_of_isIso (u.stalkMap a)
  exact (RingHom.ker_comp_of_injective (j.mapOs (u a)) h.1).trans
    (j.stalk_ker (u a)).symm

omit [Smooth X.π] in
lemma stalk_konst (i : ι) :
    (red (slice N i)).hom.ker.stalk (((specPts X).symm (v i)).val.support) =
      (red N.n).hom.ker.stalk (((specPts X).symm (v i)).val.support) := by
  let a := ((specPts S.bot).symm (closedPt S)).val.support
  have e : ((specPts X).symm (v i)).val.support = (red (slice N i)).hom a := by
    rw [← slice_act N i (closedPt S), up_act]
    rfl
  have : IsOpenImmersion (red (N.sec i)).hom :=
    MorphismProperty.of_isPullback (red_comm (N.sec i)).pb inferInstance
  have fac : (red (slice N i)).hom = (red (N.sec i)).hom ≫ (red N.n).hom := by
    rw [slice,red_comp]; rfl
  have : IsClosedImmersion ((red (N.sec i)).hom ≫ (red N.n).hom) :=
    by rw [← fac]; infer_instance
  rw [e,fac]
  exact stalk_comp_open ..

section Local

variable [IsLocalRing R]

lemma eval_konst_here (i : ι) (x : (special X).pt s)
    (hx : x.val.support = ((specPts X).symm (v i)).val.support) :
    (I X).eval ((graph (konst X (v i))).pt x).val =
      (red N.n).hom.ker.eval x.val := by
  rw [eval_konst N i, eval_eq' _ _ _ hx, stalk_konst, ← eval_eq']

omit [Smooth X.π] in
private lemma jet_sq (f : SpecEnd X) (hf : FlatJet f)
    {J : Ideal R} (hj : J ≠ ⊤) {x y : (special X).pt s}
    (h : x.map (qmk J) = y.map (qmk J)) :
    (f.pt x).map (qmk (J^2)) = (f.pt y).map (qmk (J^2)) := by
  have hs : J^2 ≤ J := Ideal.pow_le_self (by decide)
  have := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hj hs)
  have := IsLocalHom.of_surjective (qmk (J^2)) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective (qmk (J^2)) Ideal.Quotient.mk_surjective
  rw [← SFT.Hom.pt_map, ← SFT.Hom.pt_map]
  apply hf (Ideal.Quotient.factor hs)
  · rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  · apply Subtype.ext
    change (x.val.map _).map _ = (y.val.map _).map _
    rw [pt.map_map,pt.map_map, Ideal.Quotient.factor_comp_mk]
    exact congrArg Subtype.val h

/-- At a fixed point, the graph agrees with the constant graph through first order. -/
lemma agree_sq (f : SpecEnd X) (hf : FlatJet f)
    (p : Pts X) (hp : act f p = p)
    {J : Ideal R} (hj : J ≠ ⊤) (x : (special X).pt s)
    (hx : (I X).eval ((graph (konst X p)).pt x).val ≤ J) :
    ((graph (konst X p)).pt x).val.map (qmk (J^2)) =
      ((graph f).pt x).val.map (qmk (J^2)) := by
  rw [eval_graph_le, SFT.Hom.pt_map] at hx
  have he := jet_sq f hf hj hx
  have fac : konst X p ≫ f = konst X p :=
    spec_ext fun _ => by rw [act_comp,act_konst,hp]
  rw [← SFT.pt_comp, fac] at he
  change (((graph _).pt x).map _).val = (((graph _).pt x).map _).val
  apply congrArg
  rw [← SFT.Hom.pt_map, ← SFT.Hom.pt_map]
  apply prod_ext
  · rw [← SFT.pt_comp, ← SFT.pt_comp, graph_l,graph_l]
  · rw [← SFT.pt_comp, ← SFT.pt_comp, graph_r,graph_r, SFT.Hom.pt_map,SFT.Hom.pt_map]
    exact he

end Local

section

variable {A B : SchFT S.O}

/-- Support on special fiber. -/
def atPt (x : Pts A) := ((specPts A).symm x).val.support

lemma at_act (g : special A ⟶ special B) (x : Pts A) :
    atPt (act g x) = g.hom (atPt x) := by rw [atPt, up_act]; rfl

def localPt (x : Pts A) :
    (special A).pt ((special A).π.pt ((special A).X.ptOs (atPt x))) :=
  ⟨_, rfl⟩

lemma support_localPt (g : special A ⟶ special B) (x : Pts A) :
    (g.pt (localPt x)).val.support = atPt (act g x) := by
  rw [at_act]
  exact congrArg g.hom (pt.support_ptOs (atPt x))

lemma stalk_loc (g : special A ⟶ special B) (x : Pts A)
    (M : (special B).X.IdealSheafData) :
    (M.comap g.hom).stalk (atPt x) = M.eval (g.pt (localPt x)).val := by
  rw [← eval_ptOs, ← eval_pt]
  rfl

private lemma stalk_field (M : (special A).X.IdealSheafData) (x : Pts A) :
    M.stalk (atPt x) ≠ ⊤ ↔ M.eval ((specPts A).symm x).val = ⊥ := by
  rw [← mem_support_iff_stalk_ne_top, atPt, ← eval_ne_top_iff]
  exact ⟨(eq_bot_or_eq_top _).resolve_right, fun h => h.symm ▸ bot_ne_top⟩

private lemma cartier_of_stalk (M K : (special A).X.IdealSheafData) (hK : K.IsCartier)
    (h : ∀ x, M.stalk (atPt x) ≠ ⊤ → M.stalk (atPt x) = K.stalk (atPt x)) :
    M.IsCartier := by
  have := LocallyOfFiniteType.isLocallyNoetherian (special A).π
  have fg := M.fg
  refine ⟨fg, fun x => ?_⟩
  change PrincipalCartier (M.stalk x)
  by_cases hx : M.stalk x = ⊤
  · exact hx.symm ▸ PrincipalCartier.top
  obtain ⟨y,hy⟩ := SFT.exists_ratPt_mem
    ⟨x, show x ∈ closure ({x} : Set _) from subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  obtain ⟨y,rfl⟩ := (specPts A).symm.surjective y
  have hs : x ⤳ atPt y := specializes_iff_mem_closure.mpr hy
  rw [← ne_eq, ← mem_support_iff_stalk_ne_top] at hx
  have he := h y ((mem_support_iff_stalk_ne_top ..).mp (hs.mem_closed M.support.isClosed hx))
  rw [((fg.eventually_stalk_eq hK.fg he).filter_mono hs).self_of_nhds]
  exact hK.principal x

end

variable {N} (b : Bl N.n)

def exc := ((red N.n).hom.ker.comap (red b.p).hom)

def liftBase (f : SpecEnd X) := red b.p ≫ graph f

def center (f : SpecEnd X) := (I X).comap (liftBase b f).hom

omit [Smooth X.π] in
lemma fixed_iff (f : SpecEnd X) (y : Pts b.B) :
    (center b f).stalk (atPt y) ≠ ⊤ ↔ act f (b.p.pt y) = b.p.pt y := by
  rw [stalk_field,center, ← eval_pt, ← (specPts X).symm.injective.eq_iff, up_act, up_red,
    ← eval_zero, ← SFT.pt_comp]
  rfl

lemma eCart : (exc b).IsCartier := b.red_blow.isCartier

def J (y : Pts b.B) := (exc b).stalk (atPt y)

lemma pc (y : Pts b.B) : PrincipalCartier (J b y) := (eCart b).principal _

lemma here (y : Pts b.B) (i : ι) (hi : b.p.pt y = v i) :
    (I X).eval ((liftBase b (konst X (v i))).pt (localPt y)).val = J b y := by
  rw [liftBase,SFT.pt_comp,J,exc,stalk_loc]
  apply eval_konst_here
  rw [support_localPt,act_red,hi]
  rfl

lemma j_ne (y : Pts b.B) (i : ι) (hi : b.p.pt y = v i) :
    J b y ≠ ⊤ := by
  rw [← here b y i hi, ← stalk_loc, ← center, fixed_iff, act_konst,hi]

lemma local_agree (f : SpecEnd X) (hf : FlatJet f)
    (y : Pts b.B) (i : ι) (hi : b.p.pt y = v i) (fix : act f (v i) = v i) :
    ((liftBase b (konst X (v i))).pt (localPt y)).val.map (qmk (J b y ^ 2)) =
      ((liftBase b f).pt (localPt y)).val.map (qmk (J b y ^ 2)) := by
  have h := here b y i hi
  rw [liftBase,SFT.pt_comp] at h
  rw [liftBase,liftBase,SFT.pt_comp,SFT.pt_comp]
  exact agree_sq f hf _ fix (j_ne b y i hi) _ h.le

lemma cart (f : SpecEnd X) (hf : FlatJet f)
    (cover : ∀ x, act f x = x → x ∈ Set.range v) :
    (center b f).IsCartier := by
  refine cartier_of_stalk _ _ (eCart b) fun y hy => ?_
  rw [fixed_iff] at hy
  obtain ⟨i,hi⟩ := cover _ hy
  rw [← hi] at hy
  rw [center,stalk_loc]
  exact eval_eq_of_mod_sq (j_ne b y i hi.symm) (pc b y) (here b y i hi.symm)
    (local_agree b f hf y i hi.symm hy)

variable (d : Bl (diag X))

structure GraphLift (f : SpecEnd X) where
  Γ : special b.B ⟶ special d.B
  fac : Γ ≫ red d.p = liftBase b f

lemma exists_lift (f : SpecEnd X) (hf : FlatJet f)
    (cover : ∀ x, act f x = x → x ∈ Set.range v) :
    Nonempty (GraphLift b d f) := by
  obtain ⟨g,hg⟩ := (d.red_blow.universal _ (cart b f hf cover)).exists
  refine ⟨⟨⟨g,?_⟩, SFT.Hom.ext hg⟩⟩
  rw [← (red d.p).over, ← Category.assoc,hg,SFT.Hom.over]

lemma lift_pt (i : ι) : Nonempty (GraphLift b d (konst X (v i))) :=
  exists_lift b d _ (FlatJet.konst' X (v i)) fun _ hx =>
    ⟨i,(act_konst _ _).symm.trans hx⟩

variable {b d}

private lemma of_local {A B : SchFT S.O}
    {f g : special A ⟶ special B} (y : Pts A) {K : Ideal ((special A).X.Os (atPt y))}
    (hk : K ≠ ⊤)
    (he : (f.pt (localPt y)).val.map (qmk K) = (g.pt (localPt y)).val.map (qmk K)) :
    act f y = act g y := by
  have := Ideal.Quotient.nontrivial_iff.mpr hk
  have := IsLocalHom.of_surjective (qmk K) Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective (qmk K) Ideal.Quotient.mk_surjective
  apply (specPts B).symm.injective
  apply (special B).support_injective
  change atPt _ = atPt _
  rw [← support_localPt, ← support_localPt, ← pt.support_map _ (qmk K), he, pt.support_map]

lemma lifts_agree (f : SpecEnd X) (hf : FlatJet f)
    (y : Pts b.B) (i : ι) (hi : b.p.pt y = v i) (fix : act f (v i) = v i)
    (g : GraphLift b d f) (gp : GraphLift b d (konst X (v i))) :
    act gp.Γ y = act g.Γ y := by
  have hj := j_ne b y i hi
  apply of_local y hj
  have h := here b y i hi
  have he := local_agree b f hf y i hi fix
  rw [← gp.fac,SFT.pt_comp] at h he
  rw [← g.fac,SFT.pt_comp] at he
  exact d.red_blow.pt_agree hj (pc b y) h he

lemma unique_away (d : Bl (diag X)) (f : SpecEnd X) (x : Pts X)
    (ne : act f x ≠ x) :
    ∃! z, act (red d.p) z = act (graph f) x := by
  let a := (graph f).pt ((specPts X).symm x)
  have pc : PrincipalCartier ((I X).eval a.val) := by
    rcases eq_bot_or_eq_top ((I X).eval a.val) with h|h
    · exact (ne (by rw [act_def, (eval_zero _ _).mp h, Equiv.apply_symm_apply])).elim
    · rw [h]; exact PrincipalCartier.top
  obtain ⟨z,hz⟩ := (d.red_blow.existsUnique_pt a.val pc).exists
  let z' : (special d.B).ratPt :=
    ⟨z, by rw [← (red d.p).over, pt.pt_comp, hz]; exact a.property⟩
  refine ⟨specPts d.B z', ?_, fun w hw => ?_⟩
  · beta_reduce
    rw [act_specPts,act_def]
    exact congrArg _ (Subtype.ext hz)
  · apply (specPts d.B).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext (d.red_blow.pt_unique pc
      (congrArg Subtype.val ((specPts _).injective hw)) hz)

variable (P : N.Parts b)

lemma GraphLift.away (i : ι) (gp : GraphLift b d (konst X (v i))) (j : ι)
    (hne : v j ≠ v i) :
    ∃ z, red (P.k j ≫ b.j) ≫ gp.Γ = konst _ z := by
  obtain ⟨z,-,u⟩ := unique_away d (konst X (v i)) (v j) (by rwa [act_konst,ne_comm])
  refine ⟨z, spec_ext fun x => ?_⟩
  rw [act_konst,act_comp,act_red,SFT.pt_comp]
  apply u
  rw [← act_comp,gp.fac,liftBase,act_comp,act_red,P.projects]

lemma GraphLift.agree (f : SpecEnd X) (hf : FlatJet f)
    (i : ι) (fix : act f (v i) = v i)
    (g : GraphLift b d f) (gp : GraphLift b d (konst X (v i))) :
    red (P.k i ≫ b.j) ≫ g.Γ = red (P.k i ≫ b.j) ≫ gp.Γ := by
  refine spec_ext fun x => ?_
  rw [act_comp,act_comp,act_red,SFT.pt_comp]
  exact (lifts_agree f hf _ i (P.projects i x) fix g gp).symm

/-! ## Putting it together -/

variable [IsProjective X.π] (T : Theory S)

def GraphLift.coh {f : SpecEnd X} (g : GraphLift b d f) :
    Coh.Graph (T.pull (X.fst X)) (T.pull (X.snd X))
      (T.pull d.p) (T.pull b.p) (T.sp f) where
  σ := T.sp (graph f)
  left := by rw [T.then_sp, graph_l, T.sp_id]
  right := by rw [T.then_sp, graph_r]
  Γ := T.sp g.Γ
  lift := by rw [T.then_sp, g.fac, liftBase, T.sp_then]

lemma trace_data {n : ℕ} (hn : 5 ≤ n) (hd : Dim X n)
    (f : SpecEnd X) (hf : FlatJet f) (h : (T.H X).M 2) (hh : T.Detects f h)
    [Finite ι] (fix : ∀ i, act f (v i) = v i)
    (cover : ∀ x, act f x = x → x ∈ Set.range v) (inj : Function.Injective v) :
    Nonempty (Coh.TraceData n (T.sp f) ι) := by
  obtain ⟨N⟩ := PointCenter.nonempty inj
  obtain ⟨b⟩ := Bl.nonempty N.n
  obtain ⟨P⟩ := N.parts_nonempty b
  obtain ⟨d⟩ := Bl.nonempty (diag X)
  obtain ⟨g⟩ := exists_lift b d f hf cover
  let G (i) := (lift_pt b d i).some
  refine ⟨{
    large := hn
    pA := T.pd hd
    H := _
    l := _
    r := _
    prod := T.product X X
    Δ := T.pull (diag X)
    left := by rw [← T.pull_comp, diag_l, T.pull_id]
    right := by rw [← T.pull_comp, diag_r, T.pull_id]
    B := _
    E := _
    b := _
    a := _
    j := _
    mvΔ := d.short T
    pB := ?_
    pE := ?_
    N := _
    C := _
    J := _
    n := _
    π := _
    exc := _
    ρ := _
    mv := b.short T
    pN := T.pd N.dim
    hl := ?_
    part := _
    res := _
    union := T.union P.union
    g := g.coh T
    h := h
    killed := hh.1
    detect := hh.2
    pt i := T.sp (konst X (v i))
    trace_pt i := T.konst_trace (v i)
    pt_high i _ hi := T.konst_high (v i) hi.ne'
    G i := (G i).coh T
    here := ?_
    away := ?_ }⟩
  · rw [show 4*(n:ℤ) = 2*((n+n:ℕ):ℤ) by omega]
    exact T.pd (d.dimB (hd.prod hd))
  · rw [show 4*(n:ℤ)-2 = 2*((n+n-1:ℕ):ℤ) by omega]
    exact T.pd (d.dimE (hd.prod hd))
  · exact T.lclass (b.dimE hd)
  · intro i
    change T.sp g.Γ ≫ _ = T.sp (G i).Γ ≫ _
    rw [← T.pull_comp,T.sp_then,T.sp_then,g.agree P f hf i (fix i) (G i)]
  · intro i j ne
    change (T.sp (G i).Γ ≫ _).app 2 = _
    obtain ⟨z,hz⟩ := (G i).away P i j (inj.ne ne)
    rw [← T.pull_comp,T.sp_then,hz,T.konst_high z (by decide)]

lemma trace_large {n : ℕ} (hn : 5 ≤ n) (hd : Dim X n)
    (f : SpecEnd X) (hf : IsTraceable f) (h : (T.H X).M 2) (hh : T.Detects f h) :
    Coh.eTrace (T.sp f) = count f := by
  have := hf.finite
  obtain ⟨data⟩ := trace_data T hn hd f hf.jet h hh
    (fun i : Fixed f => i.property) (fun x hx => ⟨⟨x,hx⟩,rfl⟩) Subtype.val_injective
  exact data.trace

end OAI.NumberTheory.Transcendence.Deep.Weil.Trace

namespace OAI.NumberTheory.Transcendence.Deep.Weil

theorem TraceFormula.assemblyStep : TraceFormula where
  trace T _ _ _ _ hd _ hf := T.trace_of_large
    (fun _ _ _ _ g z hn hdim hg hz => Trace.trace_large T hn hdim g hg z hz)
    hd hf

end OAI.NumberTheory.Transcendence.Deep.Weil
