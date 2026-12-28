import Rainbow
import Lean
open Lean
set_option pp.funBinderTypes true
set_option pp.deepTerms true
set_option pp.maxSteps 2000000
set_option maxHeartbeats 10000000
#eval IO.println "MAIN BEGIN"
#print Rainbow.Matches
#print Rainbow.Link.Join
#print Rainbow.Link.Unique
#print Rainbow.Damage.many
#print Rainbow.Damage.family
#print Rainbow.Damage.Window
#print Rainbow.Link.Protected
#print Rainbow.Damage.Budget
#print Rainbow.Damage.thresholdB
#print Rainbow.Damage.scaleB
#print Rainbow.Damage.TriLaw
#print Rainbow.Damage.TwoLaw
#print Rainbow.Damage.FromGrid
#print Rainbow.Routes.Middle
#print Rainbow.Damage.Cyclic
#print Rainbow.Book.adj
#print Rainbow.Book.arc
#print Rainbow.Damage.joint
#print Rainbow.cubeScale
#check Rainbow.Damage.packB
#check Rainbow.Damage.gridMiddle
#check Rainbow.Book.spineRoutes
#check Rainbow.Book.bookTop
#check Rainbow.Book.bookCycle
#check Rainbow.Book.bookLaw
#check Rainbow.Damage.floorB
#check Rainbow.Damage.matchB
#check Rainbow.Damage.tri
#check Rainbow.Damage.familyB
#check Rainbow.Damage.held
#check Rainbow.Book.pagesB
#check Rainbow.Book.drawB
#check Rainbow.Book.bookGrid
#check Rainbow.Damage.budgetSide
#check Rainbow.Damage.smallBooks
#check Rainbow.Damage.floorPower
#check Rainbow.Damage.constrained
#check Rainbow.Damage.breaks
#check Rainbow.Damage.bridgeCounter
#check Rainbow.Damage.survivors
#check Rainbow.Damage.denseB
#check Rainbow.Damage.blend
#check Rainbow.Damage.takeFirst
#check Rainbow.Damage.cutB
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Caps
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.scale
#print Rainbow.Book.Page
#print Rainbow.Graph.DegeneracyTwo
#print Rainbow.Graph.HasCycle
#print Rainbow.Gem.Thin
#print Rainbow.Gem.Relaxed
#print Rainbow.SmallTrees.TwoTree
#print Rainbow.Cone.Centre
#print Rainbow.Cone.Linear
#print Rainbow.Canopy.Deep
#print Rainbow.Canopy.Barrier
#print Rainbow.Canopy.Light
#print Rainbow.Canopy.factor
#print Rainbow.Canopy.cost
#print Rainbow.Canopy.rate
#print Rainbow.Canopy.Apex
#print Rainbow.Canopy.Grown
#print Rainbow.Canopy.Tile
#print Rainbow.Canopy.Layers
#print Rainbow.Canopy.multiplier
#print Rainbow.Canopy.Four
#print Rainbow.Canopy.Low
#print Rainbow.Canopy.Miss
#print Rainbow.Canopy.Scattered
#print Rainbow.Canopy.Branching
#print Rainbow.Canopy.FiveFourths
#print Rainbow.Canopy.LinearOrderGrowth
#print Rainbow.Canopy.Between
#print Rainbow.Canopy.Bottleneck
#print Rainbow.Canopy.StarBase
#print Rainbow.Canopy.TurnBase
#print Rainbow.Canopy.Handle
#print Rainbow.Gluing.Middle
#print Rainbow.Canopy.cone
#print Rainbow.Canopy.pathFan
#print Rainbow.Canopy.twin
#print Rainbow.Gluing.Hub
#print Rainbow.Gluing.Rich
#print Rainbow.Gluing.Fits
#print Rainbow.Gluing.Dense
#print Rainbow.Gluing.High
#print Rainbow.Hinge.Frame
#print Rainbow.Hinge.Arm
#print Rainbow.Hinge.Flexible
#print Rainbow.Hinge.allowance
#print Rainbow.Hinge.width
#print Rainbow.Hinge.Pattern
#print Rainbow.Hinge.Decision
#print Rainbow.Gem.square
#print Rainbow.Link.Avoid
#print Rainbow.Scar.Relaxed
#print Rainbow.Scar.Supply
#print Rainbow.Scar.Guard
#print Rainbow.Scar.Recipe
#print Rainbow.Scar.Clean
#print Rainbow.Scar.Estimate
#print Rainbow.Scar.Active
#print Rainbow.Scar.Stock
#print Rainbow.Scar.divi
#print Rainbow.Skew.Marked
#print Rainbow.Skew.Funded
#print Rainbow.Skew.root
#print Rainbow.Skew.scale
#print Rainbow.Skew.short
#print Rainbow.Skew.Law
#eval IO.println "PROOF ApexLaw.classification"
set_option pp.proofs true in
#print Rainbow.ApexLaw.classification
#eval IO.println "PROOF Skew.treeLaw"
set_option pp.proofs true in
#print Rainbow.Skew.treeLaw
#eval IO.println "PROOF Skew.gemEdges"
set_option pp.proofs true in
#print Rainbow.Skew.gemEdges
#eval IO.println "PROOF Skew.gemShape"
set_option pp.proofs true in
#print Rainbow.Skew.gemShape
#eval IO.println "PROOF Skew.gemLaw"
set_option pp.proofs true in
#print Rainbow.Skew.gemLaw
#eval IO.println "PROOF Skew.separation"
set_option pp.proofs true in
#print Rainbow.Skew.separation
#eval IO.println "PROOF Skew.refute"
set_option pp.proofs true in
#print Rainbow.Skew.refute
#eval IO.println "PROOF Bough.branchLaw"
set_option pp.proofs true in
#print Rainbow.Bough.branchLaw
#eval IO.println "PROOF Skew.commonEdgeLaw"
set_option pp.proofs true in
#print Rainbow.Skew.commonEdgeLaw
#eval IO.println "PROOF Skew.conclude"
set_option pp.proofs true in
#print Rainbow.Skew.conclude
#eval IO.println "PROOF Scar.stock"
set_option pp.proofs true in
#print Rainbow.Scar.stock
#eval IO.println "PROOF Scar.single"
set_option pp.proofs true in
#print Rainbow.Scar.single
#eval IO.println "PROOF Skew.wall"
set_option pp.proofs true in
#print Rainbow.Skew.wall
#eval IO.println "PROOF Skew.upper"
set_option pp.proofs true in
#print Rainbow.Skew.upper
#eval IO.println "MAIN END"
#check Rainbow.Gem.allocate
#print axioms Rainbow.Gem.allocate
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
#check Rainbow.Routes.allowance_count
#print axioms Rainbow.Routes.allowance_count
#check Rainbow.Routes.credit_step
#print axioms Rainbow.Routes.credit_step
#check Rainbow.Routes.band
#print axioms Rainbow.Routes.band
#check Rainbow.Routes.trimmed_sum
#print axioms Rainbow.Routes.trimmed_sum
#check Rainbow.Routes.terminal
#print axioms Rainbow.Routes.terminal
#check Rainbow.allocate
#print axioms Rainbow.allocate
#check Rainbow.upper_half
#print axioms Rainbow.upper_half
#check Rainbow.any_budget
#print axioms Rainbow.any_budget
#check Rainbow.Hinge.incidence
#print axioms Rainbow.Hinge.incidence
#check Rainbow.Hinge.incident
#print axioms Rainbow.Hinge.incident
#check Rainbow.Hinge.join_arms
#print axioms Rainbow.Hinge.join_arms
#check Rainbow.Hinge.deep_frame
#print axioms Rainbow.Hinge.deep_frame
#check Rainbow.Link.path_read
#print axioms Rainbow.Link.path_read
#check Rainbow.Link.pasting
#print axioms Rainbow.Link.pasting
#check Rainbow.Link.colour_glue
#print axioms Rainbow.Link.colour_glue
#check Rainbow.Link.copy
#print axioms Rainbow.Link.copy
#check Rainbow.Link.assemble
#print axioms Rainbow.Link.assemble
#check Rainbow.Damage.packB
#print axioms Rainbow.Damage.packB
#check Rainbow.Damage.gridMiddle
#print axioms Rainbow.Damage.gridMiddle
#check Rainbow.Book.spineRoutes
#print axioms Rainbow.Book.spineRoutes
#check Rainbow.Book.bookTop
#print axioms Rainbow.Book.bookTop
#check Rainbow.Book.bookCycle
#print axioms Rainbow.Book.bookCycle
#check Rainbow.Book.bookLaw
#print axioms Rainbow.Book.bookLaw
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
#check Rainbow.Book.book_bound
#print axioms Rainbow.Book.book_bound
#check Rainbow.Book.book_witness
#print axioms Rainbow.Book.book_witness
#check Rainbow.Book.grow
#print axioms Rainbow.Book.grow
#check Rainbow.Book.every_order
#print axioms Rainbow.Book.every_order
#check Rainbow.Book.parameters
#print axioms Rainbow.Book.parameters
#check Rainbow.Book.all_books
#print axioms Rainbow.Book.all_books
#check Rainbow.Book.books
#print axioms Rainbow.Book.books
#check Rainbow.Bough.two_views
#print axioms Rainbow.Bough.two_views
#check Rainbow.Bough.trimmed
#print axioms Rainbow.Bough.trimmed
#check Rainbow.Bough.limit
#print axioms Rainbow.Bough.limit
#check Rainbow.Bough.liveTree
#print axioms Rainbow.Bough.liveTree
#check Rainbow.Bough.allCones
#print axioms Rainbow.Bough.allCones
#check Rainbow.Bough.branchLaw
#print axioms Rainbow.Bough.branchLaw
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
#check Rainbow.Link.rectangle
#print axioms Rainbow.Link.rectangle
#check Rainbow.Link.certified_sub
#print axioms Rainbow.Link.certified_sub
#check Rainbow.Link.across_pair
#print axioms Rainbow.Link.across_pair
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
#check Rainbow.Canopy.simultaneous_lower
#print axioms Rainbow.Canopy.simultaneous_lower
#check Rainbow.Canopy.above_linear
#print axioms Rainbow.Canopy.above_linear
#check Rainbow.Canopy.linear_iff
#print axioms Rainbow.Canopy.linear_iff
#check Rainbow.Canopy.interval
#print axioms Rainbow.Canopy.interval
#check Rainbow.Canopy.bottleneck
#print axioms Rainbow.Canopy.bottleneck
#check Rainbow.Canopy.residual
#print axioms Rainbow.Canopy.residual
#check Rainbow.Canopy.classification
#print axioms Rainbow.Canopy.classification
#check Rainbow.Hinge.flexible_cover
#print axioms Rainbow.Hinge.flexible_cover
#check Rainbow.Hinge.collapse
#print axioms Rainbow.Hinge.collapse
#check Rainbow.Hinge.force_frame
#print axioms Rainbow.Hinge.force_frame
#check Rainbow.Damage.star_capacity
#print axioms Rainbow.Damage.star_capacity
#check Rainbow.Damage.sharp_colour_converse
#print axioms Rainbow.Damage.sharp_colour_converse
#check Rainbow.Damage.ordered_no_ring
#print axioms Rainbow.Damage.ordered_no_ring
#check Rainbow.Damage.unit_cycle
#print axioms Rainbow.Damage.unit_cycle
#check Rainbow.Damage.reserve_obstruction
#print axioms Rainbow.Damage.reserve_obstruction
#check Rainbow.Damage.cycle_reserve_iff
#print axioms Rainbow.Damage.cycle_reserve_iff
#check Rainbow.Canopy.mass_limit
#print axioms Rainbow.Canopy.mass_limit
#check Rainbow.bridge_room
#print axioms Rainbow.bridge_room
#check Rainbow.long_bridge
#print axioms Rainbow.long_bridge
#check Rainbow.Damage.Peels.blocks
#print axioms Rainbow.Damage.Peels.blocks
#check Rainbow.Damage.prescribed_reserve
#print axioms Rainbow.Damage.prescribed_reserve
#check Rainbow.Damage.blocks_at_reserve
#print axioms Rainbow.Damage.blocks_at_reserve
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
#check Rainbow.Gluing.restrict_copy
#print axioms Rainbow.Gluing.restrict_copy
#check Rainbow.Gluing.simultaneous
#print axioms Rainbow.Gluing.simultaneous
#check Rainbow.Gluing.criterion
#print axioms Rainbow.Gluing.criterion
#check Rainbow.Gluing.full
#print axioms Rainbow.Gluing.full
#check Rainbow.Routes.missed
#print axioms Rainbow.Routes.missed
#check Rainbow.Routes.crossing
#print axioms Rainbow.Routes.crossing
#check Rainbow.Routes.alternative
#print axioms Rainbow.Routes.alternative
#check Rainbow.Damage.walk_from_pool
#print axioms Rainbow.Damage.walk_from_pool
#check Rainbow.Damage.spliced_grid
#print axioms Rainbow.Damage.spliced_grid
#check Rainbow.Damage.combined_cost
#print axioms Rainbow.Damage.combined_cost
#check Rainbow.Damage.recover
#print axioms Rainbow.Damage.recover
#check Rainbow.Damage.mask_control
#print axioms Rainbow.Damage.mask_control
#check Rainbow.Damage.survive_grid
#print axioms Rainbow.Damage.survive_grid
#check Rainbow.Hinge.separate
#print axioms Rainbow.Hinge.separate
#check Rainbow.Hinge.decide_apex
#print axioms Rainbow.Hinge.decide_apex
#check Rainbow.Hinge.two_trees
#print axioms Rainbow.Hinge.two_trees
#check Rainbow.Hinge.classification
#print axioms Rainbow.Hinge.classification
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
#check Rainbow.Canopy.descend
#print axioms Rainbow.Canopy.descend
#check Rainbow.Canopy.obstruction
#print axioms Rainbow.Canopy.obstruction
#check Rainbow.Canopy.two_views
#print axioms Rainbow.Canopy.two_views
#check Rainbow.Canopy.one_view
#print axioms Rainbow.Canopy.one_view
#check Rainbow.Book.book_upper
#print axioms Rainbow.Book.book_upper
#check Rainbow.Book.quotas
#print axioms Rainbow.Book.quotas
#check Rainbow.Book.diamond_witness
#print axioms Rainbow.Book.diamond_witness
#check Rainbow.Book.diamond
#print axioms Rainbow.Book.diamond
#check Rainbow.Book.local_bound
#print axioms Rainbow.Book.local_bound
#check Rainbow.Book.diamond_bound
#print axioms Rainbow.Book.diamond_bound
#check Rainbow.Book.union_cost
#print axioms Rainbow.Book.union_cost
#check Rainbow.Book.Grid.cost
#print axioms Rainbow.Book.Grid.cost
#check Rainbow.Book.Grid.disjoint_sides
#print axioms Rainbow.Book.Grid.disjoint_sides
#check Rainbow.Book.Grid.free_tip
#print axioms Rainbow.Book.Grid.free_tip
#check Rainbow.Book.Grid.compare_edges
#print axioms Rainbow.Book.Grid.compare_edges
#check Rainbow.Book.Grid.impossible
#print axioms Rainbow.Book.Grid.impossible
#check Rainbow.Book.delete_step
#print axioms Rainbow.Book.delete_step
#check Rainbow.double_bound
#print axioms Rainbow.double_bound
#check Rainbow.targets_cover
#print axioms Rainbow.targets_cover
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
#check Rainbow.cyclic_copy_ring
#print axioms Rainbow.cyclic_copy_ring
#check Rainbow.RingSupply.spare
#print axioms Rainbow.RingSupply.spare
#check Rainbow.tint_eq
#print axioms Rainbow.tint_eq
#check Rainbow.place_rings
#print axioms Rainbow.place_rings
#check Rainbow.Routes.narrow_of_failure
#print axioms Rainbow.Routes.narrow_of_failure
#check Rainbow.Routes.control_after
#print axioms Rainbow.Routes.control_after
#check Rainbow.Routes.exceptional_block
#print axioms Rainbow.Routes.exceptional_block
#check Rainbow.Routes.force_block
#print axioms Rainbow.Routes.force_block
#check Rainbow.Routes.profile_bound
#print axioms Rainbow.Routes.profile_bound
#check Rainbow.Routes.bounded_mass
#print axioms Rainbow.Routes.bounded_mass
#check Rainbow.Book.exact_host
#print axioms Rainbow.Book.exact_host
#check Rainbow.Book.rename
#print axioms Rainbow.Book.rename
#check Rainbow.Book.base_host
#print axioms Rainbow.Book.base_host
#check Rainbow.Gem.any_larger
#print axioms Rainbow.Gem.any_larger
#check Rainbow.Canopy.degeneracy
#print axioms Rainbow.Canopy.degeneracy
#check Rainbow.Canopy.simple
#print axioms Rainbow.Canopy.simple
#check Rainbow.Canopy.grow
#print axioms Rainbow.Canopy.grow
#check Rainbow.Canopy.long_path
#print axioms Rainbow.Canopy.long_path
#check Rainbow.Canopy.two_forks
#print axioms Rainbow.Canopy.two_forks
#check Rainbow.Canopy.double_star
#print axioms Rainbow.Canopy.double_star
#check Rainbow.Canopy.fourth_order
#print axioms Rainbow.Canopy.fourth_order
#check Rainbow.cubeScale_pow
#print axioms Rainbow.cubeScale_pow
#check Rainbow.cube_floor
#print axioms Rainbow.cube_floor
#check Rainbow.range_budget
#print axioms Rainbow.range_budget
#check Rainbow.scale_budget
#print axioms Rainbow.scale_budget
#check Rainbow.Routes.indexed_paint
#print axioms Rainbow.Routes.indexed_paint
#check Rainbow.Routes.fenced_paint
#print axioms Rainbow.Routes.fenced_paint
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
#check Rainbow.Routes.divisor_pos
#print axioms Rainbow.Routes.divisor_pos
#check Rainbow.Routes.simultaneous_budget
#print axioms Rainbow.Routes.simultaneous_budget
#check Rainbow.Routes.cube_fit
#print axioms Rainbow.Routes.cube_fit
#check Rainbow.Routes.robust_budget
#print axioms Rainbow.Routes.robust_budget
#check Rainbow.Book.Frame.pos
#print axioms Rainbow.Book.Frame.pos
#check Rainbow.Book.Frame.sp
#print axioms Rainbow.Book.Frame.sp
#check Rainbow.Book.Frame.shortD
#print axioms Rainbow.Book.Frame.shortD
#check Rainbow.Book.Frame.shortJ
#print axioms Rainbow.Book.Frame.shortJ
#check Rainbow.Book.Frame.large_cap
#print axioms Rainbow.Book.Frame.large_cap
#check Rainbow.Book.Frame.nr
#print axioms Rainbow.Book.Frame.nr
#check Rainbow.Book.Frame.exceptions
#print axioms Rainbow.Book.Frame.exceptions
#check Rainbow.Book.Frame.dim
#print axioms Rainbow.Book.Frame.dim
#check Rainbow.Book.Frame.total
#print axioms Rainbow.Book.Frame.total
#check Rainbow.Book.Frame.enough
#print axioms Rainbow.Book.Frame.enough
#check Rainbow.free_bridge
#print axioms Rainbow.free_bridge
#check Rainbow.Gem.few_light
#print axioms Rainbow.Gem.few_light
#check Rainbow.Gem.small_row
#print axioms Rainbow.Gem.small_row
#check Rainbow.Gem.bright_size
#print axioms Rainbow.Gem.bright_size
#check Rainbow.Gem.layers
#print axioms Rainbow.Gem.layers
#check Rainbow.Gem.list_bound
#print axioms Rainbow.Gem.list_bound
#check Rainbow.Skew.treeLaw
#print axioms Rainbow.Skew.treeLaw
#check Rainbow.Skew.gemEdges
#print axioms Rainbow.Skew.gemEdges
#check Rainbow.Skew.gemShape
#print axioms Rainbow.Skew.gemShape
#check Rainbow.Skew.gemLaw
#print axioms Rainbow.Skew.gemLaw
#check Rainbow.Skew.slice
#print axioms Rainbow.Skew.slice
#check Rainbow.Skew.separation
#print axioms Rainbow.Skew.separation
#check Rainbow.Skew.refute
#print axioms Rainbow.Skew.refute
#check Rainbow.ApexLaw.bookLabels
#print axioms Rainbow.ApexLaw.bookLabels
#check Rainbow.ApexLaw.pull
#print axioms Rainbow.ApexLaw.pull
#check Rainbow.ApexLaw.transport
#print axioms Rainbow.ApexLaw.transport
#check Rainbow.ApexLaw.classification
#print axioms Rainbow.ApexLaw.classification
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
#check Rainbow.Book.select_grid
#print axioms Rainbow.Book.select_grid
#check Rainbow.Book.Grid.left
#print axioms Rainbow.Book.Grid.left
#check Rainbow.Book.Grid.tip
#print axioms Rainbow.Book.Grid.tip
#check Rainbow.Book.Grid.right
#print axioms Rainbow.Book.Grid.right
#check Rainbow.Book.Grid.apart
#print axioms Rainbow.Book.Grid.apart
#check Rainbow.Book.Grid.color
#print axioms Rainbow.Book.Grid.color
#check Rainbow.Book.Grid.red
#print axioms Rainbow.Book.Grid.red
#check Rainbow.Book.Grid.light
#print axioms Rainbow.Book.Grid.light
#check Rainbow.Book.Grid.columns
#print axioms Rainbow.Book.Grid.columns
#check Rainbow.Book.Grid.lift_left
#print axioms Rainbow.Book.Grid.lift_left
#check Rainbow.Book.Grid.lift_right
#print axioms Rainbow.Book.Grid.lift_right
#check Rainbow.Book.Grid.repeat_color
#print axioms Rainbow.Book.Grid.repeat_color
#check Rainbow.Book.Grid.units
#print axioms Rainbow.Book.Grid.units
#check Rainbow.Book.Grid.deviation
#print axioms Rainbow.Book.Grid.deviation
#check Rainbow.Book.Grid.red_again
#print axioms Rainbow.Book.Grid.red_again
#check Rainbow.Book.Grid.spine_red
#print axioms Rainbow.Book.Grid.spine_red
#check Rainbow.Book.Grid.thin_cost
#print axioms Rainbow.Book.Grid.thin_cost
#check Rainbow.Book.Grid.expensive
#print axioms Rainbow.Book.Grid.expensive
#check Rainbow.Book.Grid.thick_cost
#print axioms Rainbow.Book.Grid.thick_cost
#check Rainbow.Gem.inside_cap
#print axioms Rainbow.Gem.inside_cap
#check Rainbow.Gem.outside_cap
#print axioms Rainbow.Gem.outside_cap
#check Rainbow.Gem.right_sym
#print axioms Rainbow.Gem.right_sym
#check Rainbow.Gem.sum_outside
#print axioms Rainbow.Gem.sum_outside
#check Rainbow.Gem.sum_inside
#print axioms Rainbow.Gem.sum_inside
#check Rainbow.Gem.right_mass
#print axioms Rainbow.Gem.right_mass
#check Rainbow.Gem.group_total
#print axioms Rainbow.Gem.group_total
#check Rainbow.harmonic
#print axioms Rainbow.harmonic
#check Rainbow.Routes.survives
#print axioms Rainbow.Routes.survives
#check Rainbow.Routes.masked_caps
#print axioms Rainbow.Routes.masked_caps
#check Rainbow.Routes.masked_loss
#print axioms Rainbow.Routes.masked_loss
#check Rainbow.Routes.resilient
#print axioms Rainbow.Routes.resilient
#check Rainbow.Damage.floorB
#print axioms Rainbow.Damage.floorB
#check Rainbow.Damage.matchB
#print axioms Rainbow.Damage.matchB
#check Rainbow.Damage.tri
#print axioms Rainbow.Damage.tri
#check Rainbow.Damage.familyB
#print axioms Rainbow.Damage.familyB
#check Rainbow.Canopy.map_layers
#print axioms Rainbow.Canopy.map_layers
#check Rainbow.Canopy.grow_layers
#print axioms Rainbow.Canopy.grow_layers
#check Rainbow.Canopy.any_larger
#print axioms Rainbow.Canopy.any_larger
#check Rainbow.Canopy.construct
#print axioms Rainbow.Canopy.construct
#check Rainbow.Gem.symmetric
#print axioms Rainbow.Gem.symmetric
#check Rainbow.Gem.mixed_cost
#print axioms Rainbow.Gem.mixed_cost
#check Rainbow.Gem.bill_add
#print axioms Rainbow.Gem.bill_add
#check Rainbow.Gem.split_mass
#print axioms Rainbow.Gem.split_mass
#check Rainbow.Gem.bill_sum
#print axioms Rainbow.Gem.bill_sum
#check Rainbow.Gem.ledger
#print axioms Rainbow.Gem.ledger
#check Rainbow.Damage.local_obstruction
#print axioms Rainbow.Damage.local_obstruction
#check Rainbow.Damage.vertex_obstruction
#print axioms Rainbow.Damage.vertex_obstruction
#check Rainbow.Damage.cyclic_family
#print axioms Rainbow.Damage.cyclic_family
#check Rainbow.Damage.joint_law
#print axioms Rainbow.Damage.joint_law
#check Rainbow.Damage.family_law
#print axioms Rainbow.Damage.family_law
#check Rainbow.Graph.copy_of_degrees
#print axioms Rainbow.Graph.copy_of_degrees
#check Rainbow.Graph.linear_lower
#print axioms Rainbow.Graph.linear_lower
#check Rainbow.sparse_lists
#print axioms Rainbow.sparse_lists
#check Rainbow.Damage.by_degree
#print axioms Rainbow.Damage.by_degree
#check Rainbow.Damage.by_total
#print axioms Rainbow.Damage.by_total
#check Rainbow.Damage.trim
#print axioms Rainbow.Damage.trim
#check Rainbow.Damage.local_transfer
#print axioms Rainbow.Damage.local_transfer
#check Rainbow.Damage.held
#print axioms Rainbow.Damage.held
#check Rainbow.Damage.Window.pack
#print axioms Rainbow.Damage.Window.pack
#check Rainbow.Damage.joint_pos
#print axioms Rainbow.Damage.joint_pos
#check Rainbow.Damage.joint_floor
#print axioms Rainbow.Damage.joint_floor
#check Rainbow.Damage.many_lower
#print axioms Rainbow.Damage.many_lower
#check Rainbow.Link.grow_ratio
#print axioms Rainbow.Link.grow_ratio
#check Rainbow.Link.compare
#print axioms Rainbow.Link.compare
#check Rainbow.Link.mixed_sub
#print axioms Rainbow.Link.mixed_sub
#check Rainbow.Link.simple_sub
#print axioms Rainbow.Link.simple_sub
#check Rainbow.Link.mixed_sparse
#print axioms Rainbow.Link.mixed_sparse
#check Rainbow.Link.four_cycle
#print axioms Rainbow.Link.four_cycle
#check Rainbow.Link.example_family
#print axioms Rainbow.Link.example_family
#check Rainbow.Link.pos_zero
#print axioms Rainbow.Link.pos_zero
#check Rainbow.Link.pos_end
#print axioms Rainbow.Link.pos_end
#check Rainbow.Link.pos_mid
#print axioms Rainbow.Link.pos_mid
#check Rainbow.Link.restrict_left
#print axioms Rainbow.Link.restrict_left
#check Rainbow.Link.restrict_right
#print axioms Rainbow.Link.restrict_right
#check Rainbow.Link.upper
#print axioms Rainbow.Link.upper
#check Rainbow.Routes.moment
#print axioms Rainbow.Routes.moment
#check Rainbow.Canopy.slot_size
#print axioms Rainbow.Canopy.slot_size
#check Rainbow.Canopy.whole
#print axioms Rainbow.Canopy.whole
#check Rainbow.Canopy.split_fixed
#print axioms Rainbow.Canopy.split_fixed
#check Rainbow.Canopy.extra_le
#print axioms Rainbow.Canopy.extra_le
#check Rainbow.Canopy.layout
#print axioms Rainbow.Canopy.layout
#check Rainbow.Canopy.mosaic_sym
#print axioms Rainbow.Canopy.mosaic_sym
#check Rainbow.Canopy.account
#print axioms Rainbow.Canopy.account
#check Rainbow.Book.layers
#print axioms Rainbow.Book.layers
#check Rainbow.Nested.allocate
#print axioms Rainbow.Nested.allocate
#check Rainbow.Cone.tree_count
#print axioms Rainbow.Cone.tree_count
#check Rainbow.Cone.tree_linear
#print axioms Rainbow.Cone.tree_linear
#check Rainbow.Gem.short_lists
#print axioms Rainbow.Gem.short_lists
#check Rainbow.Gem.unlisted
#print axioms Rainbow.Gem.unlisted
#check Rainbow.Graph.OrderedSplit.split
#print axioms Rainbow.Graph.OrderedSplit.split
#check Rainbow.Graph.ordered_of_copy
#print axioms Rainbow.Graph.ordered_of_copy
#check Rainbow.Graph.simultaneous_ordered
#print axioms Rainbow.Graph.simultaneous_ordered
#check Rainbow.Graph.ordered_upper
#print axioms Rainbow.Graph.ordered_upper
#check Rainbow.Graph.ordered_threshold
#print axioms Rainbow.Graph.ordered_threshold
#check Rainbow.Routes.routed_copy
#print axioms Rainbow.Routes.routed_copy
#check Rainbow.Routes.from_block
#print axioms Rainbow.Routes.from_block
#check Rainbow.Routes.subdivision_budget
#print axioms Rainbow.Routes.subdivision_budget
#check Rainbow.Routes.middle_of_obstruction
#print axioms Rainbow.Routes.middle_of_obstruction
#check Rainbow.Routes.middle
#print axioms Rainbow.Routes.middle
#check Rainbow.Routes.many_edges
#print axioms Rainbow.Routes.many_edges
#check Rainbow.Routes.complete_order
#print axioms Rainbow.Routes.complete_order
#check Rainbow.Routes.both_large
#print axioms Rainbow.Routes.both_large
#check Rainbow.Link.lower
#print axioms Rainbow.Link.lower
#check Rainbow.Link.order_of_budget
#print axioms Rainbow.Link.order_of_budget
#check Rainbow.Link.transmission
#print axioms Rainbow.Link.transmission
#check Rainbow.Link.minimum_bound
#print axioms Rainbow.Link.minimum_bound
#check Rainbow.Link.flexible
#print axioms Rainbow.Link.flexible
#check Rainbow.Link.splice_order
#print axioms Rainbow.Link.splice_order
#check Rainbow.Link.local_density
#print axioms Rainbow.Link.local_density
#check Rainbow.Routes.light_at
#print axioms Rainbow.Routes.light_at
#check Rainbow.Routes.short_lists
#print axioms Rainbow.Routes.short_lists
#check Rainbow.Routes.unlisted
#print axioms Rainbow.Routes.unlisted
#check Rainbow.Book.extend
#print axioms Rainbow.Book.extend
#check Rainbow.Book.transversal
#print axioms Rainbow.Book.transversal
#check Rainbow.Book.spine_cover
#print axioms Rainbow.Book.spine_cover
#check Rainbow.Book.crossing
#print axioms Rainbow.Book.crossing
#check Rainbow.Routes.routing
#print axioms Rainbow.Routes.routing
#check Rainbow.Routes.capacity
#print axioms Rainbow.Routes.capacity
#check Rainbow.Routes.obstruction
#print axioms Rainbow.Routes.obstruction
#check Rainbow.Routes.overload
#print axioms Rainbow.Routes.overload
#check Rainbow.Book.pagesB
#print axioms Rainbow.Book.pagesB
#check Rainbow.Book.drawB
#print axioms Rainbow.Book.drawB
#check Rainbow.Book.bookGrid
#print axioms Rainbow.Book.bookGrid
#check Rainbow.Unequal.construct
#print axioms Rainbow.Unequal.construct
#check Rainbow.Unequal.transport
#print axioms Rainbow.Unequal.transport
#check Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paint_mass
#check Rainbow.Book.paired
#print axioms Rainbow.Book.paired
#check Rainbow.Canopy.broaden
#print axioms Rainbow.Canopy.broaden
#check Rainbow.Canopy.fork
#print axioms Rainbow.Canopy.fork
#check Rainbow.Canopy.initial
#print axioms Rainbow.Canopy.initial
#check Rainbow.Canopy.pin
#print axioms Rainbow.Canopy.pin
#check Rainbow.Canopy.colours
#print axioms Rainbow.Canopy.colours
#check Rainbow.Canopy.few_colours
#print axioms Rainbow.Canopy.few_colours
#check Rainbow.Canopy.space_size
#print axioms Rainbow.Canopy.space_size
#check Rainbow.Canopy.base
#print axioms Rainbow.Canopy.base
#check Rainbow.Book.pay
#print axioms Rainbow.Book.pay
#check Rainbow.Book.row_ok
#print axioms Rainbow.Book.row_ok
#check Rainbow.Book.collect
#print axioms Rainbow.Book.collect
#check Rainbow.low
#print axioms Rainbow.low
#check Rainbow.core_loss
#print axioms Rainbow.core_loss
#check Rainbow.peel
#print axioms Rainbow.peel
#check Rainbow.Gluing.turn_vertices
#print axioms Rainbow.Gluing.turn_vertices
#check Rainbow.Gluing.weaken
#print axioms Rainbow.Gluing.weaken
#check Rainbow.Gluing.rich_turn
#print axioms Rainbow.Gluing.rich_turn
#check Rainbow.Gluing.info
#print axioms Rainbow.Gluing.info
#check Rainbow.Gluing.place
#print axioms Rainbow.Gluing.place
#check Rainbow.Routes.residual
#print axioms Rainbow.Routes.residual
#check Rainbow.Routes.above_cap
#print axioms Rainbow.Routes.above_cap
#check Rainbow.Routes.Exception.restrict
#print axioms Rainbow.Routes.Exception.restrict
#check Rainbow.Routes.dark_centres
#print axioms Rainbow.Routes.dark_centres
#check Rainbow.Routes.regular_fiber
#print axioms Rainbow.Routes.regular_fiber
#check Rainbow.Routes.profile_layers
#print axioms Rainbow.Routes.profile_layers
#check Rainbow.Canopy.fourth
#print axioms Rainbow.Canopy.fourth
#check Rainbow.Canopy.forcing
#print axioms Rainbow.Canopy.forcing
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
#check Rainbow.Hinge.recognize
#print axioms Rainbow.Hinge.recognize
#check Rainbow.Hinge.handle_order
#print axioms Rainbow.Hinge.handle_order
#check Rainbow.Hinge.bottleneck_order
#print axioms Rainbow.Hinge.bottleneck_order
#check Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.mem_live
#check Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.total_live
#check Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.debit
#check Rainbow.Rectangle.fill
#print axioms Rainbow.Rectangle.fill
#check Rainbow.Canopy.short_order
#print axioms Rainbow.Canopy.short_order
#check Rainbow.Canopy.reduction
#print axioms Rainbow.Canopy.reduction
#check Rainbow.Damage.pack_copies
#print axioms Rainbow.Damage.pack_copies
#check Rainbow.Damage.avoid_many
#print axioms Rainbow.Damage.avoid_many
#check Rainbow.Damage.many_order
#print axioms Rainbow.Damage.many_order
#check Rainbow.Gem.reserve
#print axioms Rainbow.Gem.reserve
#check Rainbow.Canopy.obstruction_free
#print axioms Rainbow.Canopy.obstruction_free
#check Rainbow.Gem.host_size
#print axioms Rainbow.Gem.host_size
#check Rainbow.Gem.universal_thin
#print axioms Rainbow.Gem.universal_thin
#check Rainbow.Gem.simultaneous
#print axioms Rainbow.Gem.simultaneous
#check Rainbow.Gem.tree_bound
#print axioms Rainbow.Gem.tree_bound
#check Rainbow.Gem.path_bound
#print axioms Rainbow.Gem.path_bound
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
#check Rainbow.Routes.flip
#print axioms Rainbow.Routes.flip
#check Rainbow.Routes.distinct
#print axioms Rainbow.Routes.distinct
#check Rainbow.Routes.off_rich
#print axioms Rainbow.Routes.off_rich
#check Rainbow.Damage.Strong.stock
#print axioms Rainbow.Damage.Strong.stock
#check Rainbow.Damage.interval
#print axioms Rainbow.Damage.interval
#check Rainbow.Damage.promote_grid
#print axioms Rainbow.Damage.promote_grid
#check Rainbow.Damage.robust_join
#print axioms Rainbow.Damage.robust_join
#check Rainbow.Damage.growing_family
#print axioms Rainbow.Damage.growing_family
#check Rainbow.Canopy.Grown.apex
#print axioms Rainbow.Canopy.Grown.apex
#check Rainbow.Canopy.rooted
#print axioms Rainbow.Canopy.rooted
#check Rainbow.Canopy.Grown.constant
#print axioms Rainbow.Canopy.Grown.constant
#check Rainbow.Canopy.place
#print axioms Rainbow.Canopy.place
#check Rainbow.Canopy.lower
#print axioms Rainbow.Canopy.lower
#check Rainbow.Link.pair_flip
#print axioms Rainbow.Link.pair_flip
#check Rainbow.Link.pair_ne
#print axioms Rainbow.Link.pair_ne
#check Rainbow.Link.local_lists
#print axioms Rainbow.Link.local_lists
#check Rainbow.Link.pin
#print axioms Rainbow.Link.pin
#check Rainbow.Link.choose_grid
#print axioms Rainbow.Link.choose_grid
#check Rainbow.Link.placement
#print axioms Rainbow.Link.placement
#check Rainbow.Link.rooted_grid
#print axioms Rainbow.Link.rooted_grid
#check Rainbow.Unequal.assign
#print axioms Rainbow.Unequal.assign
#check Rainbow.Unequal.rows
#print axioms Rainbow.Unequal.rows
#check Rainbow.Cone.saturation
#print axioms Rainbow.Cone.saturation
#check Rainbow.Damage.small_product
#print axioms Rainbow.Damage.small_product
#check Rainbow.Damage.small_palette
#print axioms Rainbow.Damage.small_palette
#check Rainbow.Damage.bounded_cost
#print axioms Rainbow.Damage.bounded_cost
#check Rainbow.Scar.few_light
#print axioms Rainbow.Scar.few_light
#check Rainbow.Scar.small_row
#print axioms Rainbow.Scar.small_row
#check Rainbow.Scar.bright_size
#print axioms Rainbow.Scar.bright_size
#check Rainbow.Scar.short_lists
#print axioms Rainbow.Scar.short_lists
#check Rainbow.Scar.unlisted
#print axioms Rainbow.Scar.unlisted
#check Rainbow.Scar.layers
#print axioms Rainbow.Scar.layers
#check Rainbow.Scar.gem_bound
#print axioms Rainbow.Scar.gem_bound
#check Rainbow.Scar.medium_damage
#print axioms Rainbow.Scar.medium_damage
#check Rainbow.Scar.linkArms
#print axioms Rainbow.Scar.linkArms
#check Rainbow.Scar.fromDeep
#print axioms Rainbow.Scar.fromDeep
#check Rainbow.Scar.coverHoles
#print axioms Rainbow.Scar.coverHoles
#check Rainbow.Scar.flexibleCover
#print axioms Rainbow.Scar.flexibleCover
#check Rainbow.Scar.supply
#print axioms Rainbow.Scar.supply
#check Rainbow.Scar.info
#print axioms Rainbow.Scar.info
#check Rainbow.Scar.ofPattern
#print axioms Rainbow.Scar.ofPattern
#check Rainbow.Scar.recipe
#print axioms Rainbow.Scar.recipe
#check Rainbow.Scar.realize
#print axioms Rainbow.Scar.realize
#check Rainbow.Scar.middle
#print axioms Rainbow.Scar.middle
#check Rainbow.Scar.active
#print axioms Rainbow.Scar.active
#check Rainbow.Scar.single
#print axioms Rainbow.Scar.single
#check Rainbow.Scar.stock
#print axioms Rainbow.Scar.stock
#check Rainbow.Canopy.reduce_shape
#print axioms Rainbow.Canopy.reduce_shape
#check Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.Touch.flip
#check Rainbow.Book.no_three
#print axioms Rainbow.Book.no_three
#check Rainbow.Book.paint_sym
#print axioms Rainbow.Book.paint_sym
#check Rainbow.Book.protected_paint
#print axioms Rainbow.Book.protected_paint
#check Rainbow.Book.shifted_harmonic
#print axioms Rainbow.Book.shifted_harmonic
#check Rainbow.witness
#print axioms Rainbow.witness
#check Rainbow.square_witness
#print axioms Rainbow.square_witness
#check Rainbow.simultaneous
#print axioms Rainbow.simultaneous
#check Rainbow.Skew.chooseFloor
#print axioms Rainbow.Skew.chooseFloor
#check Rainbow.Skew.conclude
#print axioms Rainbow.Skew.conclude
#check Rainbow.Skew.cycle
#print axioms Rainbow.Skew.cycle
#check Rainbow.Skew.commonEdgeLaw
#print axioms Rainbow.Skew.commonEdgeLaw
#check Rainbow.Skew.map_marked
#print axioms Rainbow.Skew.map_marked
#check Rainbow.Skew.grow_marked
#print axioms Rainbow.Skew.grow_marked
#check Rainbow.Skew.growAll
#print axioms Rainbow.Skew.growAll
#check Rainbow.Skew.funded_base
#print axioms Rainbow.Skew.funded_base
#check Rainbow.Skew.splitLabels
#print axioms Rainbow.Skew.splitLabels
#check Rainbow.Skew.wall
#print axioms Rainbow.Skew.wall
#check Rainbow.Skew.cube
#print axioms Rainbow.Skew.cube
#check Rainbow.Skew.rootOne
#print axioms Rainbow.Skew.rootOne
#check Rainbow.Skew.shape
#print axioms Rainbow.Skew.shape
#check Rainbow.Skew.fundCopies
#print axioms Rainbow.Skew.fundCopies
#check Rainbow.Skew.upper
#print axioms Rainbow.Skew.upper
#check Rainbow.Skew.slot_size
#print axioms Rainbow.Skew.slot_size
#check Rainbow.Skew.whole
#print axioms Rainbow.Skew.whole
#check Rainbow.Skew.split_fixed
#print axioms Rainbow.Skew.split_fixed
#check Rainbow.Skew.extra_le
#print axioms Rainbow.Skew.extra_le
#check Rainbow.Skew.layout
#print axioms Rainbow.Skew.layout
#check Rainbow.Skew.space_size
#print axioms Rainbow.Skew.space_size
#check Rainbow.Skew.fixedMark
#print axioms Rainbow.Skew.fixedMark
#check Rainbow.Skew.noMarked
#print axioms Rainbow.Skew.noMarked
#check Rainbow.Gem.v_small
#print axioms Rainbow.Gem.v_small
#check Rainbow.Gem.v_bound
#print axioms Rainbow.Gem.v_bound
#check Rainbow.Gem.slots
#print axioms Rainbow.Gem.slots
#check Rainbow.Damage.budgetSide
#print axioms Rainbow.Damage.budgetSide
#check Rainbow.Damage.smallBooks
#print axioms Rainbow.Damage.smallBooks
#check Rainbow.SmallTrees.small_isos
#print axioms Rainbow.SmallTrees.small_isos
#check Rainbow.SmallTrees.not_iso
#print axioms Rainbow.SmallTrees.not_iso
#check Rainbow.SmallTrees.book_twoTree
#print axioms Rainbow.SmallTrees.book_twoTree
#check Rainbow.SmallTrees.square_twoTree
#print axioms Rainbow.SmallTrees.square_twoTree
#check Rainbow.SmallTrees.iso_threshold
#print axioms Rainbow.SmallTrees.iso_threshold
#check Rainbow.SmallTrees.edge_infinite
#print axioms Rainbow.SmallTrees.edge_infinite
#check Rainbow.SmallTrees.small_threshold
#print axioms Rainbow.SmallTrees.small_threshold
#check Rainbow.SmallTrees.large_copy
#print axioms Rainbow.SmallTrees.large_copy
#check Rainbow.SmallTrees.square_copy
#print axioms Rainbow.SmallTrees.square_copy
#check Rainbow.Gem.thin_map
#print axioms Rainbow.Gem.thin_map
#check Rainbow.Gem.thin_grow
#print axioms Rainbow.Gem.thin_grow
#check Rainbow.Gem.thin_paint
#print axioms Rainbow.Gem.thin_paint
#check Rainbow.Gem.edge_bound
#print axioms Rainbow.Gem.edge_bound
#check Rainbow.Gem.no_gem
#print axioms Rainbow.Gem.no_gem
#check Rainbow.Gem.no_book
#print axioms Rainbow.Gem.no_book
#check Rainbow.Book.count_same
#print axioms Rainbow.Book.count_same
#check Rainbow.Book.row_palette
#print axioms Rainbow.Book.row_palette
#check Rainbow.Book.few_light
#print axioms Rainbow.Book.few_light
#check Rainbow.Book.small_row
#print axioms Rainbow.Book.small_row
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
#check Rainbow.Routes.subdivided_paths
#print axioms Rainbow.Routes.subdivided_paths
#check Rainbow.Routes.realize_copy
#print axioms Rainbow.Routes.realize_copy
#check Rainbow.Routes.place_available
#print axioms Rainbow.Routes.place_available
#check Rainbow.Gluing.page_flip
#print axioms Rainbow.Gluing.page_flip
#check Rainbow.Gluing.rich_flip
#print axioms Rainbow.Gluing.rich_flip
#check Rainbow.Gluing.lists_of_failure
#print axioms Rainbow.Gluing.lists_of_failure
#check Rainbow.Gluing.forcing
#print axioms Rainbow.Gluing.forcing
#check Rainbow.Damage.floorPower
#print axioms Rainbow.Damage.floorPower
#check Rainbow.Damage.constrained
#print axioms Rainbow.Damage.constrained
#check Rainbow.Damage.breaks
#print axioms Rainbow.Damage.breaks
#check Rainbow.Damage.bridgeCounter
#print axioms Rainbow.Damage.bridgeCounter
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
#check Rainbow.Damage.cyclic_tight
#print axioms Rainbow.Damage.cyclic_tight
#check Rainbow.Damage.vertex_volume
#print axioms Rainbow.Damage.vertex_volume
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
#check Rainbow.Link.ready_of_drop
#print axioms Rainbow.Link.ready_of_drop
#check Rainbow.Link.two
#print axioms Rainbow.Link.two
#check Rainbow.Link.bridge
#print axioms Rainbow.Link.bridge
#check Rainbow.Link.transmit
#print axioms Rainbow.Link.transmit
#check Rainbow.Link.promote
#print axioms Rainbow.Link.promote
#check Rainbow.Link.quota
#print axioms Rainbow.Link.quota
#check Rainbow.Book.one_page
#print axioms Rainbow.Book.one_page
#check Rainbow.Book.separation
#print axioms Rainbow.Book.separation
#check Rainbow.Hinge.cover_pairs
#print axioms Rainbow.Hinge.cover_pairs
#check Rainbow.Gem.exact_bill
#print axioms Rainbow.Gem.exact_bill
#check Rainbow.Gem.thin_split
#print axioms Rainbow.Gem.thin_split
#check Rainbow.Gem.sizes
#print axioms Rainbow.Gem.sizes
#check Rainbow.Gem.base_case
#print axioms Rainbow.Gem.base_case
#check Rainbow.book_budget
#print axioms Rainbow.book_budget
#check Rainbow.Cone.pattern_of_copy
#print axioms Rainbow.Cone.pattern_of_copy
#check Rainbow.Cone.simultaneous
#print axioms Rainbow.Cone.simultaneous
#check Rainbow.Cone.exclude
#print axioms Rainbow.Cone.exclude
#check Rainbow.Cone.threshold
#print axioms Rainbow.Cone.threshold
#check Rainbow.Cone.noncone
#print axioms Rainbow.Cone.noncone
#check Rainbow.Canopy.simultaneous
#print axioms Rainbow.Canopy.simultaneous
#check Rainbow.Canopy.matching
#print axioms Rainbow.Canopy.matching
#check Rainbow.Canopy.scales
#print axioms Rainbow.Canopy.scales
#check Rainbow.Canopy.gap
#print axioms Rainbow.Canopy.gap
#check Rainbow.Book.not_small
#print axioms Rainbow.Book.not_small
#check Rainbow.Book.three_choices
#print axioms Rainbow.Book.three_choices
#check Rainbow.Book.transfer
#print axioms Rainbow.Book.transfer
#check Rainbow.Damage.Peels.no_triangle
#print axioms Rainbow.Damage.Peels.no_triangle
#check Rainbow.Damage.clears_all
#print axioms Rainbow.Damage.clears_all
#check Rainbow.Damage.triangle_obstruction
#print axioms Rainbow.Damage.triangle_obstruction
#check Rainbow.Damage.triangle_fixed_exact
#print axioms Rainbow.Damage.triangle_fixed_exact
#check Rainbow.Damage.sharp_orders
#print axioms Rainbow.Damage.sharp_orders
#check Rainbow.Damage.triangle_reserve_exact
#print axioms Rainbow.Damage.triangle_reserve_exact
#check Rainbow.Hinge.info
#print axioms Rainbow.Hinge.info
#check Rainbow.Hinge.place
#print axioms Rainbow.Hinge.place
#check Rainbow.Hinge.simultaneous
#print axioms Rainbow.Hinge.simultaneous
#check Rainbow.Hinge.criterion
#print axioms Rainbow.Hinge.criterion
#check Rainbow.Link.reverse_reach
#print axioms Rainbow.Link.reverse_reach
#check Rainbow.Link.descend
#print axioms Rainbow.Link.descend
#check Rainbow.Link.clean_row
#print axioms Rainbow.Link.clean_row
#check Rainbow.Link.deep_room
#print axioms Rainbow.Link.deep_room
#check Rainbow.Link.wide
#print axioms Rainbow.Link.wide
#check Rainbow.Link.mixed
#print axioms Rainbow.Link.mixed
#check Rainbow.Link.connect
#print axioms Rainbow.Link.connect
#check Rainbow.Unequal.debit
#print axioms Rainbow.Unequal.debit
#check Rainbow.Cuts.parameters
#print axioms Rainbow.Cuts.parameters
#check Rainbow.upper
#print axioms Rainbow.upper
#check Rainbow.Damage.survivors
#print axioms Rainbow.Damage.survivors
#check Rainbow.Damage.denseB
#print axioms Rainbow.Damage.denseB
#check Rainbow.Damage.blend
#print axioms Rainbow.Damage.blend
#check Rainbow.Damage.takeFirst
#print axioms Rainbow.Damage.takeFirst
#check Rainbow.Damage.cutB
#print axioms Rainbow.Damage.cutB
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
#check Rainbow.Damage.colour_block
#print axioms Rainbow.Damage.colour_block
#check Rainbow.Damage.transversal
#print axioms Rainbow.Damage.transversal
#check Rainbow.Damage.uniform_many
#print axioms Rainbow.Damage.uniform_many
#check Rainbow.Damage.many_sqrt
#print axioms Rainbow.Damage.many_sqrt
#check Rainbow.Damage.many_upper
#print axioms Rainbow.Damage.many_upper
#check Rainbow.Cuts.save
#print axioms Rainbow.Cuts.save
#check Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.progress
#check Rainbow.Cuts.splitSize
#print axioms Rainbow.Cuts.splitSize
#check Rainbow.Routes.weighted_cover
#print axioms Rainbow.Routes.weighted_cover
#check Rainbow.Routes.weighted_tail
#print axioms Rainbow.Routes.weighted_tail
run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    unless (`Rainbow).isPrefixOf moduleName do IO.println s!"EXT_OLEAN {moduleName}"
    if (`Rainbow).isPrefixOf moduleName then
      unless info.constants.size == info.constNames.size do
        throwError "slot count at {moduleName}"
      for ci in info.constants, id in info.constNames do
        unless ci.name == id do throwError "slot mismatch {id}"
        IO.println s!"SLOT_TYPE {moduleName} {ci.name} {ci.type}"
        let deps ← collectAxioms ci.name
        for ax in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unapproved axiom {ax} at {ci.name}"
        IO.println s!"PROJECT_AX {moduleName} {ci.name} {deps.toList}"
        if let .thmInfo _ := ci then
          IO.println s!"PROJECT_THM {moduleName} {ci.name}"
          if (`_private).isPrefixOf ci.name then
            let axs ← collectAxioms ci.name
            IO.println s!"PRIVATE_THM {moduleName} {ci.name} {axs.toList}"
      for id in info.constNames do
        IO.println s!"PROJECT_DECL {moduleName} {id}"
        decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
