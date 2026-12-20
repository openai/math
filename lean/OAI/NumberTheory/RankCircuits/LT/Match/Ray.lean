module
public import OAI.NumberTheory.RankCircuits.LT.Match.Desk
public import OAI.NumberTheory.RankCircuits.LT.Match.Beam
public import OAI.NumberTheory.RankCircuits.LT.Match.Post

/-! Transport across split spots, and stamp arbitrary words there. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (t : Flight F E) {r : Row} (w : Spot E r)

def ray : GL2 (Ade F) →* GL2 (Ade E) :=
  w.place.postG.comp (w.place.readG.comp (Ade.mapG t.i))

@[fun_prop] lemma continuous_ray : Continuous (ray t w) :=
  w.place.continuous_postG.comp (w.place.continuous_readG.comp (by fun_prop))

lemma beam_ray (g) : Beam w (Ade.mapG t.i g) (ray t w g) :=
  ⟨Rooted.postG w.place _, w.place.readG_postG _⟩

lemma ray_post {v} (e : w.under t.i = v) (g) :
    ray t w (v.place.postG g) = w.place.postG (Spot.mapG t.i e g) := by
  simp only [ray, MonoidHom.coe_comp, Function.comp_apply]
  rw [← Spot.mapG_place_readG t.i e, Place.readG_postG]

def shine : Parcel F →⋆ₐ[ℂ] Parcel E :=
  pushHom (ray t w) (continuous_ray t w)

lemma shine_post {v} (e : w.under t.i = v) (A : Amp (GL2 v.F)) :
    shine t w (A.push v.place.postG) =
      (A.push (Spot.mapG t.i e)).push w.place.postG := by
  rw [shine, pushHom_apply,
      push_push _ v.place.continuous_postG (continuous_ray t w),
      push_push _ (Spot.continuous_mapG t.i e) w.place.continuous_postG]
  exact congrArg (fun f => A.push f) (funext (ray_post t w e))

lemma shine_root (A) : (shine t w A).Local {w.place} :=
  (A.within_univ.push _).mono (by rintro _ ⟨g,_,rfl⟩; exact (beam_ray t w g).root)

lemma shine_commute (u : Spot E r) {A B} (h : Commute A B) :
    Commute (shine t w A) (shine t u B) := by
  by_cases e : w = u
  · subst u; exact h.map _
  · exact (shine_root t w A).commute (shine_root t u B)
      (Set.disjoint_singleton.mpr fun k => e (from_place k))

lemma shine_turn (A) :
    (shine t (w.under t.job) A).push (Ade.mapG t.job) = shine t w A := by
  rw [shine, pushHom_apply, push_push _ (continuous_ray t _) (by fun_prop)]
  suffices h : ∀ g, Ade.mapG t.job (ray t (w.under t.job) g) = ray t w g from
    congrArg (fun f => A.push f) (funext h)
  exact fun g => (beam_ray t (w.under t.job) g).turn.unique (beam_ray t w g)

lemma shine_match {v} (e : w.under t.i = v) (hs : t.Split v)
    {A : Parcel F} (ha : A.Local {v.place}) :
    t.Matches (shine t w A) A := by
  rw [Flight.Matches, shine, pushHom_apply,
      push_push _ (continuous_ray t w) t.continuous_castUp]
  exact ha.within.push_eq (by fun_prop) (by fun_prop)
    (fun g hg => congrArg traceDet ((beam_ray t w g).fold e hg hs))

theorem shine_word {τ : Type*} {v : Spot F r} (hs : t.Split v)
    {up : τ → Parcel E} {down : τ → Parcel F}
    (root : ∀ i, (down i).Local {v.place})
    (hc : ∀ i j, Commute (down i) (down j))
    (link : ∀ i, ∃ w : Spot E r, w.under t.i = v ∧ up i = shine t w (down i))
    (l : List τ) :
    Stamp t {v.place} (l.map up).prod (l.map down).prod := by
  choose w hw e using link
  have loc : (l.map down).prod.Local {v.place} :=
    .list_prod (by simpa using fun i _ => root i)
  rw [funext e]
  refine ⟨.list_prod ?_, loc, ?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
    exact (shine_root t (w i) _).mono
      (Set.singleton_subset_iff.mpr (congrArg Spot.place (hw i)))
  · obtain ⟨u,hu⟩ := Spot.under_surjective t.i v
    refine (align (fun i z => shine t z (down i)) (fun _ _ => shine_turn ..)
      (fun i _ j _ => shine_commute _ _ _ (hc i j)) w (fun _ => u)
      (fun i => (hw i).trans hu.symm) l).trans ?_
    have k := shine_match t u hu hs loc
    rw [map_list_prod, List.map_map] at k
    exact k

end OAI.NumberTheory.RankCircuits.LT.Match
