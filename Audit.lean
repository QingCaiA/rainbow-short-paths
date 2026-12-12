import Rainbow
import Lean

open Lean
set_option pp.funBinderTypes true

#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Caps
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Matches
#print Rainbow.cubeScale
#print Rainbow.Book.Format
#print Rainbow.Book.paint
#print Rainbow.Routes.Fence
#print Rainbow.Routes.Packets
#print Rainbow.Routes.Slots
#print Rainbow.Routes.Narrow
#print Rainbow.Routes.Outside
#print Rainbow.Routes.Rich
#print Rainbow.Routes.Grid
#print Rainbow.Routes.Adj
#print Rainbow.Routes.End
#print Rainbow.Routes.Placed
#print Rainbow.Routes.Sub
#print Rainbow.Routes.Complete
#print Rainbow.Routes.Middle
#print Rainbow.Routes.InFormat
#print Rainbow.Routes.Safe
#print Rainbow.Routes.Start
#print Rainbow.Routes.Long.Theta
#print Rainbow.Routes.Long.Arc

-- Rainbow.Basic

-- Rainbow.Counts
#check Rainbow.mem_pairs
#print axioms Rainbow.mem_pairs
#check Rainbow.mem_nbr
#print axioms Rainbow.mem_nbr
#check Rainbow.mass_mono
#print axioms Rainbow.mass_mono
#check Rainbow.Caps.sub
#print axioms Rainbow.Caps.sub
#check Rainbow.mass_sum
#print axioms Rainbow.mass_sum
#check Rainbow.mass_le
#print axioms Rainbow.mass_le
#check Rainbow.mass_bound
#print axioms Rainbow.mass_bound
#check Rainbow.mass_rows
#print axioms Rainbow.mass_rows
#check Rainbow.across
#print axioms Rainbow.across
#check Rainbow.degree_bound
#print axioms Rainbow.degree_bound
#check Rainbow.mass_drop
#print axioms Rainbow.mass_drop
#check Rainbow.remove_loss
#print axioms Rainbow.remove_loss

-- Rainbow.Spines
#check Rainbow.Book.mem_sel
#print axioms Rainbow.Book.mem_sel
#check Rainbow.Book.all_count
#print axioms Rainbow.Book.all_count
#check Rainbow.Book.smaller
#print axioms Rainbow.Book.smaller
#check Rainbow.Book.split_count
#print axioms Rainbow.Book.split_count
#check Rainbow.Book.swap_count
#print axioms Rainbow.Book.swap_count
#check Rainbow.Book.times
#print axioms Rainbow.Book.times
#check Rainbow.Book.below
#print axioms Rainbow.Book.below
#check Rainbow.Book.by_label
#print axioms Rainbow.Book.by_label
#check Rainbow.Book.freq_sum
#print axioms Rainbow.Book.freq_sum
#check Rainbow.Book.mem_pop
#print axioms Rainbow.Book.mem_pop
#check Rainbow.Book.pop_bound
#print axioms Rainbow.Book.pop_bound
#check Rainbow.Book.total_rows
#print axioms Rainbow.Book.total_rows
#check Rainbow.Book.both
#print axioms Rainbow.Book.both

-- Rainbow.Moment
#check Rainbow.Routes.moment
#print axioms Rainbow.Routes.moment
#check Rainbow.Routes.heavy
#print axioms Rainbow.Routes.heavy
#check Rainbow.Routes.rectangle
#print axioms Rainbow.Routes.rectangle

-- Rainbow.SpineDegree
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row

-- Rainbow.Tips
#check Rainbow.Book.bright_size
#print axioms Rainbow.Book.bright_size
#check Rainbow.Book.cap_many
#print axioms Rainbow.Book.cap_many
#check Rainbow.Book.star_fiber
#print axioms Rainbow.Book.star_fiber
#check Rainbow.Book.short_lists
#print axioms Rainbow.Book.short_lists
#check Rainbow.Book.unlisted
#print axioms Rainbow.Book.unlisted

-- Rainbow.Outside
#check Rainbow.Routes.light_at
#print axioms Rainbow.Routes.light_at
#check Rainbow.Routes.few_unlit
#print axioms Rainbow.Routes.few_unlit
#check Rainbow.Routes.restricted_row
#print axioms Rainbow.Routes.restricted_row
#check Rainbow.Routes.short_lists
#print axioms Rainbow.Routes.short_lists
#check Rainbow.Routes.unlisted
#print axioms Rainbow.Routes.unlisted

-- Rainbow.Layers
#check Rainbow.Routes.not_small
#print axioms Rainbow.Routes.not_small
#check Rainbow.Routes.layers
#print axioms Rainbow.Routes.layers

-- Rainbow.SparseBound
#check Rainbow.Routes.sparse_bound
#print axioms Rainbow.Routes.sparse_bound

-- Rainbow.Budget
#check Rainbow.scale_large
#print axioms Rainbow.scale_large
#check Rainbow.budget_of_divisors
#print axioms Rainbow.budget_of_divisors
#check Rainbow.eventual_budget
#print axioms Rainbow.eventual_budget
#check Rainbow.square_budget
#print axioms Rainbow.square_budget
#check Rainbow.strong_budget
#print axioms Rainbow.strong_budget

-- Rainbow.FanBudget
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.scale_budget
#print axioms Rainbow.scale_budget

-- Rainbow.EmbedDefs
#check Rainbow.ring_next
#print axioms Rainbow.ring_next
#check Rainbow.Rings.info
#print axioms Rainbow.Rings.info
#check Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.info
#check Rainbow.ForestOver.mono
#print axioms Rainbow.ForestOver.mono
#check Rainbow.one_ring
#print axioms Rainbow.one_ring

-- Rainbow.EmbedRings
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings

-- Rainbow.Embed
#check Rainbow.layer_nested
#print axioms Rainbow.layer_nested
#check Rainbow.layer_sub
#print axioms Rainbow.layer_sub
#check Rainbow.layer_next
#print axioms Rainbow.layer_next
#check Rainbow.place_forest
#print axioms Rainbow.place_forest
#check Rainbow.layer_mass
#print axioms Rainbow.layer_mass
#check Rainbow.layer_supply
#print axioms Rainbow.layer_supply
#check Rainbow.embed_pseudoforest
#print axioms Rainbow.embed_pseudoforest

-- Rainbow.Trail
#check Rainbow.mem_vert
#print axioms Rainbow.mem_vert
#check Rainbow.mem_link
#print axioms Rainbow.mem_link
#check Rainbow.verts_le
#print axioms Rainbow.verts_le
#check Rainbow.links_le
#print axioms Rainbow.links_le
#check Rainbow.Trail.start
#print axioms Rainbow.Trail.start
#check Rainbow.snoc_old
#print axioms Rainbow.snoc_old
#check Rainbow.snoc_last
#print axioms Rainbow.snoc_last
#check Rainbow.add_inj
#print axioms Rainbow.add_inj
#check Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.diff_snoc
#check Rainbow.Trail.step
#print axioms Rainbow.Trail.step
#check Rainbow.Trail.close
#print axioms Rainbow.Trail.close
#check Rainbow.verts_snoc
#print axioms Rainbow.verts_snoc
#check Rainbow.links_snoc
#print axioms Rainbow.links_snoc
#check Rainbow.Trail.clean
#print axioms Rainbow.Trail.clean
#check Rainbow.RingIn.mono
#print axioms Rainbow.RingIn.mono

-- Rainbow.EmbedGraph
#check Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.degree_two
#check Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.find_cycle
#check Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.sub
#check Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.arc
#check Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.two
#check Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.neighbors
#check Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.exhaust
#check Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.Circuit.avoid
#check Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient_regular
#check Rainbow.Graph.orient
#print axioms Rainbow.Graph.orient
#check Rainbow.Graph.oriented
#print axioms Rainbow.Graph.oriented

-- Rainbow.Star
#check Rainbow.Sparse.used
#print axioms Rainbow.Sparse.used
#check Rainbow.Sparse.room
#print axioms Rainbow.Sparse.room
#check Rainbow.fresh
#print axioms Rainbow.fresh
#check Rainbow.next_trail
#print axioms Rainbow.next_trail
#check Rainbow.Sparse.path
#print axioms Rainbow.Sparse.path
#check Rainbow.collision
#print axioms Rainbow.collision
#check Rainbow.Sparse.cycle
#print axioms Rainbow.Sparse.cycle
#check Rainbow.big_star
#print axioms Rainbow.big_star

-- Rainbow.Peel
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel

-- Rainbow.Return
#check Rainbow.deep_sub
#print axioms Rainbow.deep_sub
#check Rainbow.deep_loss
#print axioms Rainbow.deep_loss
#check Rainbow.step_out
#print axioms Rainbow.step_out
#check Rainbow.return_path
#print axioms Rainbow.return_path
#check Rainbow.seed
#print axioms Rainbow.seed
#check Rainbow.return_forced
#print axioms Rainbow.return_forced
#check Rainbow.square_low
#print axioms Rainbow.square_low

-- Rainbow.Harmonic
#check Rainbow.harmonic
#print axioms Rainbow.harmonic

-- Rainbow.Delete
#check Rainbow.charge
#print axioms Rainbow.charge
#check Rainbow.square_delete
#print axioms Rainbow.square_delete
#check Rainbow.forbidden_clean
#print axioms Rainbow.forbidden_clean
#check Rainbow.find_red
#print axioms Rainbow.find_red
#check Rainbow.cycle_delete
#print axioms Rainbow.cycle_delete

-- Rainbow.Finite
#check Rainbow.square_bound
#print axioms Rainbow.square_bound
#check Rainbow.square
#print axioms Rainbow.square
#check Rainbow.cycle_bound
#print axioms Rainbow.cycle_bound
#check Rainbow.bound_mono
#print axioms Rainbow.bound_mono
#check Rainbow.protected_ring
#print axioms Rainbow.protected_ring
#check Rainbow.force
#print axioms Rainbow.force

-- Rainbow.UpperPlan

-- Rainbow.UpperCuts
#check Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.refund
#check Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.spent
#check Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.afford
#check Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.splitCut
#check Rainbow.Cuts.star
#print axioms Rainbow.Cuts.star
#check Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pull
#check Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.pullMany
#check Rainbow.Cuts.base
#print axioms Rainbow.Cuts.base
#check Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.emptyReady
#check Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyZero
#check Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.manyOne
#check Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.stepEdges
#check Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.twice
#check Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.cross
#check Rainbow.Cuts.least
#print axioms Rainbow.Cuts.least
#check Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.clusters
#check Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.stars

-- Rainbow.UpperSplit
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize

-- Rainbow.UpperPotential
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress

-- Rainbow.UpperGrowth
#check Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.grow
#check Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.mass_le
#check Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.total_le
#check Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.mass_spend
#check Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.stillLarge
#check Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.trim
#check Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.reserve
#check Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.exactOrder
#check Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.extend

-- Rainbow.Upper
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper

-- Rainbow.Realize
#check Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_sym
#check Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_mass
#check Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.glue_cycle
#check Rainbow.Realization.on_set
#print axioms Rainbow.Realization.on_set
#check Rainbow.realize
#print axioms Rainbow.realize

-- Rainbow.Threshold
#check Rainbow.RingIn.copy
#print axioms Rainbow.RingIn.copy
#check Rainbow.family_budget
#print axioms Rainbow.family_budget
#check Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_divisor
#check Rainbow.pseudoforest_lower
#print axioms Rainbow.pseudoforest_lower
#check Rainbow.square_lower
#print axioms Rainbow.square_lower
#check Rainbow.cyclic_upper
#print axioms Rainbow.cyclic_upper
#check Rainbow.pseudoforest_threshold
#print axioms Rainbow.pseudoforest_threshold
#check Rainbow.cycle_threshold
#print axioms Rainbow.cycle_threshold
#check Rainbow.square_threshold
#print axioms Rainbow.square_threshold

-- Rainbow.Graph
#check Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.copy_iff
#check Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.universal_iff
#check Rainbow.Graph.threshold
#print axioms Rainbow.Graph.threshold
#check Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.edge_insert
#check Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.connected_sparse
#check Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.dense_cycle
#check Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Graph.unicyclic_threshold

-- Rainbow.AnyBudget
#check Rainbow.any_budget
#print axioms Rainbow.any_budget

-- Rainbow.Simultaneous
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous

-- Rainbow.Rich
#check Rainbow.Routes.flip
#print axioms Rainbow.Routes.flip
#check Rainbow.Routes.distinct
#print axioms Rainbow.Routes.distinct
#check Rainbow.Routes.off_rich
#print axioms Rainbow.Routes.off_rich
#check Rainbow.Routes.force_grid
#print axioms Rainbow.Routes.force_grid
#check Rainbow.Routes.grid_budget
#print axioms Rainbow.Routes.grid_budget

-- Rainbow.BookGraph
#check Rainbow.Book.simple
#print axioms Rainbow.Book.simple
#check Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.diamond_graph
#check Rainbow.Book.from_pack
#print axioms Rainbow.Book.from_pack
#check Rainbow.Book.to_page
#print axioms Rainbow.Book.to_page
#check Rainbow.Book.page_ring
#print axioms Rainbow.Book.page_ring

-- Rainbow.Packing
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing

-- Rainbow.Shield
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint

-- Rainbow.Rectangle
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill

-- Rainbow.Charges
#check Rainbow.Book.mass_eq
#print axioms Rainbow.Book.mass_eq
#check Rainbow.Book.twice_forward
#print axioms Rainbow.Book.twice_forward
#check Rainbow.Book.internal
#print axioms Rainbow.Book.internal
#check Rainbow.Book.total_price
#print axioms Rainbow.Book.total_price
#check Rainbow.Book.price_cap
#print axioms Rainbow.Book.price_cap
#check Rainbow.Book.star_price
#print axioms Rainbow.Book.star_price

-- Rainbow.Payments
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect

-- Rainbow.Paired
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired

-- Rainbow.Fence
#check Rainbow.Routes.indexed_paint
#print axioms Rainbow.Routes.indexed_paint
#check Rainbow.Routes.fenced_paint
#print axioms Rainbow.Routes.fenced_paint

-- Rainbow.Allocation
#check Rainbow.Routes.exact_host
#print axioms Rainbow.Routes.exact_host
#check Rainbow.Routes.rename
#print axioms Rainbow.Routes.rename
#check Rainbow.Routes.base_host
#print axioms Rainbow.Routes.base_host
#check Rainbow.Routes.grow
#print axioms Rainbow.Routes.grow
#check Rainbow.Routes.every_order
#print axioms Rainbow.Routes.every_order
#check Rainbow.Routes.parameters
#print axioms Rainbow.Routes.parameters
#check Rainbow.Routes.universal_fence
#print axioms Rainbow.Routes.universal_fence

-- Rainbow.PackingLaw
#check Rainbow.Routes.routing
#print axioms Rainbow.Routes.routing
#check Rainbow.Routes.capacity
#print axioms Rainbow.Routes.capacity
#check Rainbow.Routes.obstruction
#print axioms Rainbow.Routes.obstruction
#check Rainbow.Routes.overload
#print axioms Rainbow.Routes.overload

-- Rainbow.Subdivide
#check Rainbow.Routes.subdivided_paths
#print axioms Rainbow.Routes.subdivided_paths
#check Rainbow.Routes.realize_copy
#print axioms Rainbow.Routes.realize_copy
#check Rainbow.Routes.realize_rich
#print axioms Rainbow.Routes.realize_rich

-- Rainbow.Sharp
#check Rainbow.Routes.pull_slots
#print axioms Rainbow.Routes.pull_slots
#check Rainbow.Routes.in_format
#print axioms Rainbow.Routes.in_format
#check Rainbow.Routes.exact_format
#print axioms Rainbow.Routes.exact_format

-- Rainbow.Orders
#check Rainbow.Routes.from_grid
#print axioms Rainbow.Routes.from_grid
#check Rainbow.Routes.subdivision_budget
#print axioms Rainbow.Routes.subdivision_budget
#check Rainbow.Routes.middle_of_obstruction
#print axioms Rainbow.Routes.middle_of_obstruction
#check Rainbow.Routes.middle
#print axioms Rainbow.Routes.middle
#check Rainbow.Routes.many_edges
#print axioms Rainbow.Routes.many_edges
#check Rainbow.Routes.three_by
#print axioms Rainbow.Routes.three_by
#check Rainbow.Routes.four_by
#print axioms Rainbow.Routes.four_by
#check Rainbow.Routes.bundles
#print axioms Rainbow.Routes.bundles

-- Rainbow.Boundary
#check Rainbow.Routes.none_elim_eq
#print axioms Rainbow.Routes.none_elim_eq
#check Rainbow.Routes.some_elim_eq
#print axioms Rainbow.Routes.some_elim_eq
#check Rainbow.Routes.sharp_capacity
#print axioms Rainbow.Routes.sharp_capacity
#check Rainbow.Routes.no_square
#print axioms Rainbow.Routes.no_square
#check Rainbow.Routes.old_bound
#print axioms Rainbow.Routes.old_bound

-- Rainbow.Limits
#check Rainbow.Routes.peel_subdivision
#print axioms Rainbow.Routes.peel_subdivision
#check Rainbow.Routes.two_neighbours
#print axioms Rainbow.Routes.two_neighbours
#check Rainbow.Routes.Long.no_length_three_extension
#print axioms Rainbow.Routes.Long.no_length_three_extension

-- Rainbow.Uniform
#check Rainbow.Routes.safe_of_fence
#print axioms Rainbow.Routes.safe_of_fence
#check Rainbow.Routes.safe_upper
#print axioms Rainbow.Routes.safe_upper
#check Rainbow.Routes.safe_lower
#print axioms Rainbow.Routes.safe_lower
#check Rainbow.Routes.uniform_order
#print axioms Rainbow.Routes.uniform_order

-- Rainbow

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
